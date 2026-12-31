/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlockCalculus

public import TruthMines.Results.KerrDeSitterUniqueness.PhysicalBlockJets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! # Complete coordinate Ricci from exact circular block jets

For a smooth block metric with invertible blocks, all sixteen
coordinate Ricci entries are the algebraic expression in its
actual first and second jets. This is the forward computation,
independent of any Einstein hypothesis on the spacetime. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Filter Set
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlock
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open RawCircular

def blockRate (iq ig : OrbitMatrix) (dq dG : OrbitSlot→OrbitMatrix)
    (ddQ ddG : OrbitSlot→OrbitSlot→OrbitMatrix) (c a i j : CircularSlot) : ℝ :=
  match c with
  | .inl k =>
    blockSymbol (-(iq*dq k*iq)) (-(ig*dG k*ig)) dq dG a i j +
    blockSymbol iq ig (ddQ k) (ddG k) a i j
  | .inr _ => 0

def ricciJet (iq ig : OrbitMatrix) (dq dG : OrbitSlot→OrbitMatrix)
    (ddQ ddG : OrbitSlot→OrbitSlot→OrbitMatrix) (i j : CircularSlot) : ℝ :=
  ∑ a : CircularSlot, (blockRate iq ig dq dG ddQ ddG a a j i -
    blockRate iq ig dq dG ddQ ddG j a a i +
    ∑ b : CircularSlot, (blockSymbol iq ig dq dG a a b * blockSymbol iq ig dq dG b j i -
      blockSymbol iq ig dq dG a j b * blockSymbol iq ig dq dG b a i))

private theorem sumProduct_diff {A B : OrbitSlot→OrbitPlane→ℝ} {p : OrbitPlane}
    (hA : ∀ k,DifferentiableAt ℝ (A k) p) (hB : ∀ k,DifferentiableAt ℝ (B k) p) (c : ℝ) :
    DifferentiableAt ℝ (fun z=>c*∑ k : OrbitSlot,A k z * B k z) p := by
  exact (HasFDerivAt.fun_sum (fun k _ => ((hA k).mul (hB k)).hasFDerivAt)).differentiableAt.const_mul _

private theorem sumProduct_rate {A B : OrbitSlot→OrbitPlane→ℝ} {p : OrbitPlane}
    (hA : ∀ k,DifferentiableAt ℝ (A k) p) (hB : ∀ k,DifferentiableAt ℝ (B k) p)
    (c : ℝ) (d : OrbitSlot) :
    orbD d (fun z=>c*∑ k : OrbitSlot,A k z * B k z) p =
      c*∑ k : OrbitSlot,(orbD d (A k) p*B k p + A k p*orbD d (B k) p) := by
  let P (k : OrbitSlot) (z : OrbitPlane) := A k z * B k z
  let SumP : OrbitPlane→ℝ := fun z=>∑ k, P k z
  have hP (k : OrbitSlot) : DifferentiableAt ℝ (P k) p := (hA k).mul (hB k)
  have hS : DifferentiableAt ℝ SumP p :=
    (HasFDerivAt.fun_sum fun k _ => (hP k).hasFDerivAt).differentiableAt
  change (fderiv ℝ (fun z=>c*SumP z) p) (planarBasis d) = _
  rw [(hS.hasFDerivAt.const_mul c).fderiv]
  change c * (fderiv ℝ SumP p) (planarBasis d) = _
  unfold SumP
  rw [fderiv_fun_sum (fun k _=>hP k),_root_.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold P orbD
  rw [fderiv_fun_mul (hA k) (hB k)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

variable {Q G : OrbitPlane→OrbitMatrix} {U : Set OrbitPlane}
    (reg : RegularBlocks Q G U) (hQ : ∀ i j, ContDiff ℝ ∞ (fun p=>Q p i j))
    (hG : ∀ i j, ContDiff ℝ ∞ (fun p=>G p i j))
    {p : OrbitPlane} (hp : p∈U)

include reg hp in
private theorem invQ_diff (i j : OrbitSlot) :
    DifferentiableAt ℝ (fun z=>(Q z)⁻¹ i j) p :=
  (inverse_entry_derivative Q (reg.q_inv p hp) (reg.q_diff p hp) 0 i j).1
include reg hp in
private theorem invG_diff (i j : OrbitSlot) :
    DifferentiableAt ℝ (fun z=>(G z)⁻¹ i j) p :=
  (inverse_entry_derivative G (reg.g_inv p hp) (reg.g_diff p hp) 0 i j).1

include reg hp hQ hG in
theorem actual_symbol_diff (a i j : CircularSlot) :
    DifferentiableAt ℝ (fun z=>orbitChristoffel Q G z a i j) p := by
  have dQ (a i j : OrbitSlot) : DifferentiableAt ℝ (fun z=>firstBlock Q z a i j) p :=
    (first_smooth hQ a i j).differentiable (by simp) p
  have dG (a i j : OrbitSlot) : DifferentiableAt ℝ (fun z=>firstBlock G z a i j) p :=
    (first_smooth hG a i j).differentiable (by simp) p
  cases a <;> cases i <;> cases j <;>
    simp only [orbitChristoffel,orbitBlockChristoffel,blockSymbol]
  all_goals first
    | exact sumProduct_diff (fun k=>invQ_diff reg hp _ k)
        (fun k=>((dQ _ _ k).add (dQ _ _ k)).sub (dQ k _ _)) _
    | exact sumProduct_diff (fun k=>invQ_diff reg hp _ k)
        (fun k=>dG k _ _) _
    | exact sumProduct_diff (fun k=>invG_diff reg hp _ k)
        (fun k=>dG _ _ k) _
    | exact differentiableAt_const _

include reg hp hQ hG in
theorem actual_symbol_rate (c a i j : CircularSlot) :
    slotD c (fun z=>orbitChristoffel Q G z a i j) p =
      blockRate (Q p)⁻¹ (G p)⁻¹ (firstBlock Q p) (firstBlock G p)
        (secondBlock Q p) (secondBlock G p) c a i j := by
  have dQ (a i j : OrbitSlot) : DifferentiableAt ℝ (fun z=>firstBlock Q z a i j) p :=
    (first_smooth hQ a i j).differentiable (by simp) p
  have dG (a i j : OrbitSlot) : DifferentiableAt ℝ (fun z=>firstBlock G z a i j) p :=
    (first_smooth hG a i j).differentiable (by simp) p
  have iQ (d i j : OrbitSlot) :
      orbD d (fun z=>(Q z)⁻¹ i j) p = -((Q p)⁻¹*firstBlock Q p d*(Q p)⁻¹) i j :=
    (inverse_entry_derivative Q (reg.q_inv p hp) (reg.q_diff p hp) d i j).2
  have iG (d i j : OrbitSlot) :
      orbD d (fun z=>(G z)⁻¹ i j) p = -((G p)⁻¹*firstBlock G p d*(G p)⁻¹) i j :=
    (inverse_entry_derivative G (reg.g_inv p hp) (reg.g_diff p hp) d i j).2
  have drQ (d i j k : OrbitSlot) :
      orbD d (fun z=>firstBlock Q z i j k) p = secondBlock Q p d i j k := rfl
  have drG (d i j k : OrbitSlot) :
      orbD d (fun z=>firstBlock G z i j k) p = secondBlock G p d i j k := rfl
  have drQsym (d i j k : OrbitSlot) :
      orbD d (fun z=>firstBlock Q z i j k + firstBlock Q z j i k - firstBlock Q z k i j) p =
        secondBlock Q p d i j k + secondBlock Q p d j i k - secondBlock Q p d k i j := by
    have D := (((dQ i j k).hasFDerivAt.add (dQ j i k).hasFDerivAt).sub (dQ k i j).hasFDerivAt)
    change (fderiv ℝ (((fun z=>firstBlock Q z i j k)+(fun z=>firstBlock Q z j i k))-
      (fun z=>firstBlock Q z k i j)) p) (planarBasis d) = _
    rw [D.fderiv]
    rfl
  cases c with
  | inr c => rfl
  | inl c =>
    change orbD c (fun z=>orbitChristoffel Q G z a i j) p = _
    cases a <;> cases i <;> cases j <;>
      simp only [blockRate,orbitChristoffel,orbitBlockChristoffel,blockSymbol]
    · rename_i b i j
      have E := sumProduct_rate
        (A:=fun k z=>(Q z)⁻¹ b k)
        (B:=fun k z=>firstBlock Q z i j k+firstBlock Q z j i k-firstBlock Q z k i j)
        (fun k=>invQ_diff reg hp b k)
        (fun k=>((dQ i j k).add (dQ j i k)).sub (dQ k i j)) (1/2:ℝ) c
      rw [E]
      simp only [iQ,drQsym,Matrix.neg_apply,Fin.sum_univ_two]
      ring
    all_goals first
      | rw [sumProduct_rate (fun k=>invQ_diff reg hp _ k) (fun k=>dG k _ _)]
        simp only [iQ,drG,Matrix.neg_apply,Fin.sum_univ_two]
        ring
      | rw [sumProduct_rate (fun k=>invG_diff reg hp _ k) (fun k=>dG _ _ k)]
        simp only [iG,drG,Matrix.neg_apply,Fin.sum_univ_two]
        ring
      | simp [orbD]

include reg hQ hG in
theorem actual_ricci_jet (q : Vec4) (hq : orbitProj q∈U) (i j : CircularSlot) :
    ricci4 (blockLift Q G) q (slotIndex i) (slotIndex j) =
      ricciJet (Q (orbitProj q))⁻¹ (G (orbitProj q))⁻¹
        (firstBlock Q (orbitProj q)) (firstBlock G (orbitProj q))
        (secondBlock Q (orbitProj q)) (secondBlock G (orbitProj q)) i j := by
  rw [orbit_ricci Q G reg q hq (fun a i j=>actual_symbol_diff reg hQ hG hq a i j)]
  unfold ricciJet
  apply Finset.sum_congr rfl
  intro a _
  rw [actual_symbol_rate reg hQ hG hq a a j i,actual_symbol_rate reg hQ hG hq j a a i]
  rfl

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
