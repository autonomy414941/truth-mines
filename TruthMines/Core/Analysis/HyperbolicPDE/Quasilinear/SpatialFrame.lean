module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Smooth invertible local factors of the spatial principal coefficient
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SpatialFrame
/-- A real square spatial coefficient matrix. -/
abbrev Mat (n:ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Add a skew part to eliminate the degeneracy of the Gram derivative.
This identifies symmetric outputs without using derivatives of eigenvectors. -/
private def param {n:ℕ} (H:Mat n) : Mat n := H+(1/2:ℝ) • (Hᵀ*H)

private def trOp (n:ℕ) : Mat n→L[ℝ]Mat n :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap

private theorem param_smooth (n:ℕ) : ContDiff ℝ ω (param : Mat n→Mat n) := by
  change ContDiff ℝ ω (fun x:Mat n => x+(1/2:ℝ) • (trOp n x*x))
  fun_prop

private theorem param_deriv (n:ℕ) :
    HasFDerivAt (param : Mat n→Mat n) (ContinuousLinearEquiv.refl ℝ (Mat n)).toContinuousLinearMap 0 := by
  have d := ((trOp n).hasFDerivAt (x:= (0:Mat n))).mul' (hasFDerivAt_id (𝕜:=ℝ) (0:Mat n))
  have d0 : HasFDerivAt (fun x : Mat n => trOp n x*x) (0 : Mat n→L[ℝ]Mat n) 0 := by
    have ed : (trOp n (0:Mat n) • ContinuousLinearMap.id ℝ (Mat n) +
        MulOpposite.op (0:Mat n) • trOp n) = 0 := by
      ext z : 1
      change trOp n 0*z+(trOp n z)*0=(0:Mat n)
      simp
    rw [←ed]
    exact d
  have total := (hasFDerivAt_id (𝕜:=ℝ) (0:Mat n)).add (d0.const_smul (1/2:ℝ))
  have ed : (ContinuousLinearMap.id ℝ (Mat n)+(1/2:ℝ) • (0:Mat n→L[ℝ]Mat n)) =
      (ContinuousLinearEquiv.refl ℝ (Mat n)).toContinuousLinearMap := by
    ext z : 1
    change z+(1/2:ℝ) • (0:Mat n)=z
    simp
  rw [←ed]
  exact total

private theorem gram_identity {n:ℕ} (H A:Mat n) (h : param H=(1/2:ℝ) • (A-1)) (sy:A.IsSymm) :
    (1+H)ᵀ*(1+H)=A := by
  have hx : Hᵀ+(1/2:ℝ) • (Hᵀ*H)=(1/2:ℝ) • (A-1) := by
    simpa [param,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_sub,sy.eq] using congrArg Matrix.transpose h
  have tr : Hᵀ=H := add_right_cancel (hx.trans h.symm)
  have h2 := congrArg (fun X : Mat n => (2:ℝ) • X) h
  change (2:ℝ) • (H+(1/2:ℝ) • (Hᵀ*H))=(2:ℝ) • (1/2:ℝ) • (A-1) at h2
  rw [smul_add,smul_smul,smul_smul] at h2
  norm_num only [show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at h2
  rw [two_smul,tr] at h2
  rw [Matrix.transpose_add,Matrix.transpose_one,tr,add_mul,one_mul,mul_add,mul_one]
  calc
    _ = 1+(H+H+H*H) := by abel
    _ = A := by rw [h2]; abel

/-- A single genuinely smooth matrix-valued Gram factor on a neighborhood.
Only symmetric inputs are factored; the section itself is smooth on the full
matrix ambient space, so it can be composed with arbitrary local coefficients. -/
private theorem gram_near_identity (n:ℕ) : ∃ (U:Set (Mat n)) (L:Mat n→Mat n),
    IsOpen U ∧ (1:Mat n)∈U ∧ ContDiffOn ℝ ∞ L U ∧ L 1=1 ∧
      ∀ A∈U,A.IsSymm → (L A)ᵀ*L A=A := by
  let h := (param_smooth n).contDiffAt (x:=(0:Mat n))
  let d := param_deriv n
  have hn : (ω:WithTop ℕ∞) ≠ 0 := by simp
  let inv := h.localInverse (f':=ContinuousLinearEquiv.refl ℝ (Mat n)) d hn
  have z : param (0:Mat n)=0 := by simp [param]
  have iz : inv 0=0 := by simpa only [z] using h.localInverse_apply_image d hn
  have hinv : ContDiffAt ℝ ω inv 0 := by simpa only [z] using h.to_localInverse d hn
  let T := fun A:Mat n => (1/2:ℝ) • (A-1)
  have t0 : T 1=0 := by simp [T]
  have cT : ContDiff ℝ ω T := by dsimp only [T]; fun_prop
  let L := fun A:Mat n => 1+inv (T A)
  have hL : ContDiffAt ℝ ω L 1 := contDiffAt_const.add ((t0.symm ▸ hinv).comp 1 cT.contDiffAt)
  have ri : ∀ᶠ Y in 𝓝 (0:Mat n), param (inv Y)=Y := by
    have ri0 : ∀ᶠ Y in 𝓝 (param (0:Mat n)), param (inv Y)=Y :=
      (h.hasStrictFDerivAt' d hn).eventually_right_inverse
    simpa only [z] using ri0
  have tt : Tendsto T (𝓝 1) (𝓝 0) := t0 ▸ cT.continuous.continuousAt.tendsto
  have eq : ∀ᶠ A in 𝓝 (1:Mat n), A.IsSymm → (L A)ᵀ*L A=A :=
    (tt.eventually ri).mono (fun A ha sA => gram_identity _ _ ha sA)
  obtain ⟨O,hO,hc⟩ := hL.contDiffOn (m:=∞) (by simp) (by simp)
  obtain ⟨U,sub,uO,mem⟩ := mem_nhds_iff.mp (inter_mem hO eq)
  exact ⟨U,L,uO,mem,hc.mono (fun _ hx => (sub hx).1),by simp [L,t0,iz],fun A ha => (sub ha).2⟩

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem positive_gram {n:ℕ} (A:Mat n) (ha:A.PosDef) :
    ∃ c:(Mat n)ˣ,A=(c:Mat n)ᵀ*(c:Mat n) := by
  obtain ⟨b,hb,h⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp ha.isStrictlyPositive
  obtain ⟨c,rfl⟩ := hb
  exact ⟨c,by simpa [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h⟩

/-- A smooth invertible coframe, with smooth inverse, for every symmetric spatial
coefficient close to an arbitrary strictly positive center. No eigensystem is supplied. -/
theorem smooth_local_spatial_frame {n:ℕ} (A₀:Mat n) (ha:A₀.PosDef) :
    ∃ (U:Set (Mat n)) (K D:Mat n→Mat n),
      IsOpen U ∧ A₀∈U ∧ ContDiffOn ℝ ∞ K U ∧ ContDiffOn ℝ ∞ D U ∧
      ∀ A∈U,K A*D A=1 ∧ D A*K A=1 ∧ (A.IsSymm → (K A)ᵀ*K A=A) := by
  obtain ⟨c, center⟩ := positive_gram A₀ ha
  obtain ⟨V,L,oV,oneV,sL,L1,eL⟩ := gram_near_identity n
  let C:Mat n := c
  let E:Mat n := ↑c⁻¹
  have ce : C*E=1 := c.mul_inv
  have ec : E*C=1 := c.inv_mul
  let T := fun A:Mat n => Eᵀ*A*E
  have sT : ContDiff ℝ ∞ T := by dsimp only [T]; fun_prop
  have t0 : T A₀=1 := by
    change Eᵀ*A₀*E=1
    change A₀=Cᵀ*C at center
    rw [center,←mul_assoc Eᵀ,←Matrix.transpose_mul,ce, Matrix.transpose_one,one_mul,ce]
  let W := T ⁻¹' V
  have oW : IsOpen W := oV.preimage sT.continuous
  have memW : A₀∈W := by change T A₀∈V; rwa [t0]
  let K := fun A:Mat n => L (T A)*C
  have sK : ContDiffOn ℝ ∞ K W := (sL.comp sT.contDiffOn (fun _ h=>h)).mul contDiffOn_const
  have k0 : K A₀=C := by simp [K,t0,L1]
  have nearU : ∀ᶠ A in 𝓝 A₀, IsUnit (K A) :=
    (sK.continuousOn.continuousAt (oW.mem_nhds memW)).tendsto.eventually
      (Units.isOpen.mem_nhds (k0.symm ▸ c.isUnit))
  obtain ⟨U,sub,openU,memU⟩ := mem_nhds_iff.mp (inter_mem (oW.mem_nhds memW) nearU)
  have UW : U⊆W := fun _ h => (sub h).1
  have un : ∀ A∈U,IsUnit (K A) := fun _ h => (sub h).2
  let D := fun A:Mat n => Ring.inverse (K A)
  have sD : ContDiffOn ℝ ∞ D U := by
    intro A hA
    obtain ⟨k,hk⟩ := un A hA
    have hloc : ContDiffAt ℝ ∞ Ring.inverse (K A) := hk ▸ contDiffAt_ringInverse ℝ k
    exact hloc.comp_contDiffWithinAt A ((sK.mono UW) A hA)
  refine ⟨U,K,D,openU,memU,sK.mono UW,sD,fun A hA=> ⟨?_,?_,?_⟩⟩
  · exact Ring.mul_inverse_cancel _ (un A hA)
  · exact Ring.inverse_mul_cancel _ (un A hA)
  · intro hsym
    have ts : (T A).IsSymm := by
      change (Eᵀ*A*E)ᵀ=Eᵀ*A*E
      rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hsym.eq,mul_assoc]
    have heq := eL (T A) (UW hA) ts
    change (L (T A)*C)ᵀ*(L (T A)*C)=A
    rw [Matrix.transpose_mul,←mul_assoc _ (L (T A)),mul_assoc Cᵀ,heq]
    change Cᵀ*(Eᵀ*A*E)*C=A
    calc
      _ = (E*C)ᵀ*A*(E*C) := by simp only [Matrix.transpose_mul,mul_assoc]
      _ = A := by rw [ec,Matrix.transpose_one,one_mul,mul_one]

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SpatialFrame
