module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.FlagshipDefinitions
public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
import Mathlib.Tactic

/-! # Raw four-dimensional Ricci and the circular block chart

A permutation of the actual four coordinate directions identifies
the frozen coordinate curvature with the circular Christoffel
formula. No reduced Einstein equations are hypotheses. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def slotIndex : CircularSlot ≃ Fin 4 where
  toFun := Sum.elim (fun i => if i = 0 then 2 else 3) (fun i => if i = 0 then 1 else 0)
  invFun := ![Sum.inr 1,Sum.inr 0,Sum.inl 0,Sum.inl 1]
  left_inv := by intro i; cases i <;> rename_i i <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def orbitProj : Vec4 →L[ℝ] OrbitPlane :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) 2).prod
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) 3)

@[simp] theorem orbitProj_apply (q : Vec4) : orbitProj q = (q 2,q 3) := rfl

def orbitSample (p : OrbitPlane) : Vec4 := ![0,0,p.1,p.2]

@[simp] theorem orbitProj_sample (p : OrbitPlane) : orbitProj (orbitSample p) = p := by
  cases p
  rfl

abbrev orbD (a : OrbitSlot) (f : OrbitPlane → ℝ) (p : OrbitPlane) :=
  fderiv ℝ f p (planarBasis a)

def slotD (a : CircularSlot) (f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  match a with
  | .inl b => orbD b f p
  | .inr _ => 0

private theorem project_basis (a : CircularSlot) :
    orbitProj (basisVec4 (slotIndex a)) =
      match a with
      | .inl b => planarBasis b
      | .inr _ => 0 := by
  cases a <;> rename_i a <;> fin_cases a <;> rfl

theorem lift_derivative (f : OrbitPlane → ℝ) (q : Vec4)
    (hf : DifferentiableAt ℝ f (orbitProj q)) (a : CircularSlot) :
    pderiv4 (slotIndex a) (fun z => f (orbitProj z)) q = slotD a f (orbitProj q) := by
  have H := hf.hasFDerivAt.comp q orbitProj.hasFDerivAt
  change fderiv ℝ (f ∘ orbitProj) q (basisVec4 (slotIndex a)) = _
  rw [H.fderiv,ContinuousLinearMap.comp_apply,project_basis]
  cases a <;> simp [slotD]

def blockLift (Q G : OrbitPlane → OrbitMatrix) : Sym2Field4 :=
  fun q => (Matrix.fromBlocks (Q (orbitProj q)) 0 0 (G (orbitProj q))).submatrix
    slotIndex.symm slotIndex.symm

private theorem blockLift_reindex (Q G : OrbitPlane → OrbitMatrix) (q : Vec4) :
    (blockLift Q G q).submatrix slotIndex slotIndex =
      Matrix.fromBlocks (Q (orbitProj q)) 0 0 (G (orbitProj q)) := by
  ext i j
  simp [blockLift,Matrix.submatrix_apply]

private theorem inverse_blocks (Q G : OrbitMatrix) (hQ : IsUnit Q.det) (hG : IsUnit G.det) :
    (Matrix.fromBlocks Q 0 0 G)⁻¹ = Matrix.fromBlocks Q⁻¹ 0 0 G⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ hQ, Matrix.nonsing_inv_mul _ hG]
  simp

private theorem blockLift_inverse (Q G : OrbitPlane → OrbitMatrix) (q : Vec4)
    (hQ : IsUnit (Q (orbitProj q)).det) (hG : IsUnit (G (orbitProj q)).det) :
    ((blockLift Q G q)⁻¹).submatrix slotIndex slotIndex =
      Matrix.fromBlocks (Q (orbitProj q))⁻¹ 0 0 (G (orbitProj q))⁻¹ := by
  rw [←Matrix.inv_submatrix_equiv,blockLift_reindex,inverse_blocks _ _ hQ hG]

private def blockDerivative (dQ dG : OrbitSlot → OrbitMatrix) :
    CircularSlot → Matrix CircularSlot CircularSlot ℝ
  | .inl a => Matrix.fromBlocks (dQ a) 0 0 (dG a)
  | .inr _ => 0

private theorem block_metric_derivative (Q G : OrbitPlane → OrbitMatrix) (q : Vec4)
    (hQ : ∀ i j, DifferentiableAt ℝ (fun p => Q p i j) (orbitProj q))
    (hG : ∀ i j, DifferentiableAt ℝ (fun p => G p i j) (orbitProj q))
    (a i j : CircularSlot) :
    pderiv4 (slotIndex a) (fun z => blockLift Q G z (slotIndex i) (slotIndex j)) q =
      blockDerivative (firstBlock Q (orbitProj q)) (firstBlock G (orbitProj q)) a i j := by
  have E :
      (fun z => blockLift Q G z (slotIndex i) (slotIndex j)) =
        fun z => Matrix.fromBlocks (Q (orbitProj z)) 0 0 (G (orbitProj z)) i j := by
    funext z
    simpa only [Matrix.submatrix_apply] using congrFun (congrFun (blockLift_reindex Q G z) i) j
  rw [E]
  cases i <;> cases j <;>
    first
    | rw [show (fun z => Matrix.fromBlocks (Q (orbitProj z)) 0 0 (G (orbitProj z)) _ _) =
        (fun z => Q (orbitProj z) _ _) by rfl,lift_derivative _ q (hQ _ _)]
      cases a <;> rfl
    | rw [show (fun z => Matrix.fromBlocks (Q (orbitProj z)) 0 0 (G (orbitProj z)) _ _) =
        (fun z => G (orbitProj z) _ _) by rfl,lift_derivative _ q (hG _ _)]
      cases a <;> rfl
    | cases a <;> simp [blockDerivative,pderiv4]

private theorem symbol_reduction (iq ig : OrbitMatrix) (dQ dG : OrbitSlot → OrbitMatrix)
    (a i j : CircularSlot) :
    (1/2:ℝ) * ∑ k : CircularSlot, Matrix.fromBlocks iq 0 0 ig a k *
      (blockDerivative dQ dG i j k + blockDerivative dQ dG j i k -
        blockDerivative dQ dG k i j)
    = blockSymbol iq ig dQ dG a i j := by
  cases a <;> cases i <;> cases j <;>
    simp [Fintype.sum_sum_type,blockDerivative,blockSymbol,Finset.sum_neg_distrib,
      mul_neg,neg_mul] <;> ring

def orbitChristoffel (Q G : OrbitPlane → OrbitMatrix) (p : OrbitPlane) :=
  blockSymbol (Q p)⁻¹ (G p)⁻¹ (firstBlock Q p) (firstBlock G p)

theorem christoffel_blockLift (Q G : OrbitPlane → OrbitMatrix) (q : Vec4)
    (hQ : IsUnit (Q (orbitProj q)).det) (hG : IsUnit (G (orbitProj q)).det)
    (dQ : ∀ i j, DifferentiableAt ℝ (fun p => Q p i j) (orbitProj q))
    (dG : ∀ i j, DifferentiableAt ℝ (fun p => G p i j) (orbitProj q))
    (a i j : CircularSlot) :
    christoffel4 (blockLift Q G) q (slotIndex a) (slotIndex i) (slotIndex j) =
      orbitChristoffel Q G (orbitProj q) a i j := by
  unfold christoffel4 Coordinate.christoffel
  rw [←slotIndex.sum_comp]
  have I(k:CircularSlot) :
      ((blockLift Q G q)⁻¹) (slotIndex a) (slotIndex k) =
        Matrix.fromBlocks (Q (orbitProj q))⁻¹ 0 0 (G (orbitProj q))⁻¹ a k := by
    simpa only [Matrix.submatrix_apply] using
      congrFun (congrFun (blockLift_inverse Q G q hQ hG) a) k
  unfold orbitChristoffel
  rw [←symbol_reduction (Q (orbitProj q))⁻¹ (G (orbitProj q))⁻¹
    (firstBlock Q (orbitProj q)) (firstBlock G (orbitProj q)) a i j]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  change ((blockLift Q G q)⁻¹) (slotIndex a) (slotIndex k) * _ = _
  rw [I k,block_metric_derivative Q G q dQ dG,block_metric_derivative Q G q dQ dG,
    block_metric_derivative Q G q dQ dG]

theorem orbit_ricci (Q G : OrbitPlane → OrbitMatrix) {U : Set OrbitPlane}
    (reg : RegularBlocks Q G U) (q : Vec4) (hq : orbitProj q ∈ U)
    (hC : ∀ a i j, DifferentiableAt ℝ (fun p => orbitChristoffel Q G p a i j) (orbitProj q))
    (i j : CircularSlot) :
    ricci4 (blockLift Q G) q (slotIndex i) (slotIndex j) =
      ∑ a, (slotD a (fun p => orbitChristoffel Q G p a j i) (orbitProj q) -
        slotD j (fun p => orbitChristoffel Q G p a a i) (orbitProj q) +
        ∑ b, (orbitChristoffel Q G (orbitProj q) a a b * orbitChristoffel Q G (orbitProj q) b j i -
          orbitChristoffel Q G (orbitProj q) a j b * orbitChristoffel Q G (orbitProj q) b a i)) := by
  have Γ {z : Vec4} (hz : orbitProj z ∈ U) (a b c : CircularSlot) :
      christoffel4 (blockLift Q G) z (slotIndex a) (slotIndex b) (slotIndex c) =
        orbitChristoffel Q G (orbitProj z) a b c := by
    exact christoffel_blockLift Q G z (reg.q_inv _ hz) (reg.g_inv _ hz)
      (fun i j => reg.q_diff _ hz i j) (fun i j => reg.g_diff _ hz i j) a b c
  have rate (a b c d : CircularSlot) :
      pderiv4 (slotIndex a) (fun z => christoffel4 (blockLift Q G) z (slotIndex b) (slotIndex c) (slotIndex d)) q =
        slotD a (fun p => orbitChristoffel Q G p b c d) (orbitProj q) := by
    have E :
        (fun z => christoffel4 (blockLift Q G) z (slotIndex b) (slotIndex c) (slotIndex d)) =ᶠ[𝓝 q]
          fun z => orbitChristoffel Q G (orbitProj z) b c d := by
      filter_upwards [orbitProj.continuous.continuousAt (reg.isOpen.mem_nhds hq)] with z hz using Γ hz b c d
    unfold pderiv4
    rw [E.fderiv_eq]
    exact lift_derivative _ q (hC b c d) a
  unfold ricci4 Coordinate.ricci riemann4 Coordinate.riemann
  rw [←slotIndex.sum_comp]
  simp only [rate]
  apply Finset.sum_congr rfl
  intro a ha
  rw [←slotIndex.sum_comp]
  simp only [Γ hq]

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
