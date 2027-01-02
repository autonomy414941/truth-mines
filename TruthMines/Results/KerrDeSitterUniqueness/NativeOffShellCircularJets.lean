/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlockCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.CyclicJets
import all TruthMines.Results.KerrDeSitterUniqueness.CyclicJets
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Off-shell circular metric block jets

The block-jet formulas are applied before Einstein's equations are imposed.
This gives the inverse of the cyclic reduction directly for the same
coordinate Ricci tensor and not for an already-on-shell spacetime.
The original block calculus and generic polynomial jet identities are reused. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlock
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular.OffShell

structure Fields where
  μ : ℝ
  U : OrbitPlane → ℝ
  V : OrbitPlane → ℝ
  a : OrbitPlane → ℝ
  drag : OrbitPlane → ℝ
  μ_pos : 0 < μ
  U_smooth : ContDiff ℝ ∞ U
  V_smooth : ContDiff ℝ ∞ V
  a_smooth : ContDiff ℝ ∞ a
  drag_smooth : ContDiff ℝ ∞ drag
  U_pos : ∀ {p}, p ∈ Exterior → 0 < U p
  V_pos : ∀ {p}, p ∈ Exterior → 0 < V p

open Fields

def Q (S : Fields) (p : OrbitPlane) : OrbitMatrix :=
  Ernst.CircularNative.sym2 (Real.exp (2*S.a p)*S.μ^2) 0 (Real.exp (2*S.a p))

def G (S : Fields) (p : OrbitPlane) : OrbitMatrix :=
  Ernst.CircularNative.sym2 (S.V p^2) (-(S.V p^2*S.drag p)) (S.V p^2*S.drag p^2-S.U p^2)

theorem Q_det (S : Fields) (p : OrbitPlane) :
    (Q S p).det = Real.exp (2*S.a p)^2*S.μ^2 := by
  simp [Q,Ernst.CircularNative.sym2,Matrix.det_fin_two]
  ring

theorem G_det (S : Fields) (p : OrbitPlane) : (G S p).det = -(S.U p^2*S.V p^2) := by
  simp [G,Ernst.CircularNative.sym2,Matrix.det_fin_two]
  ring

theorem Q_inv (S : Fields) (p : OrbitPlane) :
    (Q S p)⁻¹ = Ernst.CircularNative.sym2 ((Real.exp (2*S.a p))⁻¹*S.μ⁻¹^2) 0 (Real.exp (2*S.a p))⁻¹ := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,Ernst.CircularNative.sym2,Matrix.mul_apply,Fin.sum_univ_two ];
    field_simp [S.μ_pos.ne',(Real.exp_pos _).ne']

theorem G_inv (S : Fields) {p : OrbitPlane} (hp : p∈Exterior) :
    (G S p)⁻¹ = Ernst.CircularNative.sym2 ((S.V p)⁻¹^2-S.drag p^2*(S.U p)⁻¹^2)
      (-(S.drag p*(S.U p)⁻¹^2)) (-((S.U p)⁻¹^2)) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G,Ernst.CircularNative.sym2,Matrix.mul_apply,Fin.sum_univ_two ] <;>
    field_simp [(S.U_pos hp).ne',(S.V_pos hp).ne'] <;> ring

theorem Q_smooth (S : Fields) (i j : OrbitSlot) : ContDiff ℝ ∞ (fun p => Q S p i j) := by
  fin_cases i <;> fin_cases j
  · exact ((contDiff_const.mul S.a_smooth).exp).mul contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_const.mul S.a_smooth).exp

theorem G_smooth (S : Fields) (i j : OrbitSlot) : ContDiff ℝ ∞ (fun p => G S p i j) := by
  fin_cases i <;> fin_cases j
  · exact (S.V_smooth).pow 2
  · exact (((S.V_smooth).pow 2).mul S.drag_smooth).neg
  · exact (((S.V_smooth).pow 2).mul S.drag_smooth).neg
  · exact ((((S.V_smooth).pow 2).mul (S.drag_smooth.pow 2))).sub ((S.U_smooth).pow 2)

theorem regularBlocks (S : Fields) : RegularBlocks (Q S) (G S) Exterior where
  isOpen := isOpen_Ioo.prod isOpen_Ioo
  q_inv := fun p _ => isUnit_iff_ne_zero.mpr (by rw [Q_det]; exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') (pow_ne_zero _ S.μ_pos.ne'))
  g_inv := fun p hp => isUnit_iff_ne_zero.mpr (by rw [G_det]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (S.U_pos hp).ne') (pow_ne_zero _ (S.V_pos hp).ne')))
  q_diff := fun p _ i j => (Q_smooth S i j).differentiable (by simp) p
  g_diff := fun p _ i j => (G_smooth S i j).differentiable (by simp) p

theorem firstQ (S : Fields) (p : OrbitPlane) (a : OrbitSlot) :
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

theorem firstG (S : Fields) (p : OrbitPlane) (a : OrbitSlot) :
    firstBlock (G S) p a =
      Ernst.CircularNative.sym2 (2*S.V p*orbD a S.V p)
        (-(2*S.V p*orbD a S.V p*S.drag p+S.V p^2*orbD a S.drag p))
        (2*S.V p*orbD a S.V p*S.drag p^2+
          S.V p^2*(2*S.drag p*orbD a S.drag p)-2*S.U p*orbD a S.U p) := by
  ext i j
  change orbD a (fun z => G S z i j) p = _
  fin_cases i <;> fin_cases j
  · change orbD a (fun z=>S.V z^2) p=2*S.V p*orbD a S.V p
    rw [orbD_pow (S.V_smooth) 2]; norm_num
  · change orbD a (fun z=>-(S.V z^2*S.drag z)) p =
      -(2*S.V p*orbD a S.V p*S.drag p+S.V p^2*orbD a S.drag p)
    rw [orbD_neg (((S.V_smooth).pow 2).mul S.drag_smooth),
      orbD_mul ((S.V_smooth).pow 2) S.drag_smooth,orbD_pow (S.V_smooth) 2]
    norm_num
  · change orbD a (fun z=>-(S.V z^2*S.drag z)) p =
      -(2*S.V p*orbD a S.V p*S.drag p+S.V p^2*orbD a S.drag p)
    rw [orbD_neg (((S.V_smooth).pow 2).mul S.drag_smooth),
      orbD_mul ((S.V_smooth).pow 2) S.drag_smooth,orbD_pow (S.V_smooth) 2]
    norm_num
  · change orbD a (fun z=>S.V z^2*S.drag z^2-S.U z^2) p =
      2*S.V p*orbD a S.V p*S.drag p^2+
        S.V p^2*(2*S.drag p*orbD a S.drag p)-2*S.U p*orbD a S.U p
    rw [orbD_sub (((S.V_smooth).pow 2).mul (S.drag_smooth.pow 2)) ((S.U_smooth).pow 2),
      orbD_mul ((S.V_smooth).pow 2) (S.drag_smooth.pow 2),
      orbD_pow (S.V_smooth) 2,orbD_pow S.drag_smooth 2,orbD_pow (S.U_smooth) 2]
    norm_num

theorem orbit_symbol_diff (S : Fields) {p : OrbitPlane} (hp : p∈Exterior)
    (a i j : CircularSlot) :
    DifferentiableAt ℝ (fun z=>orbitChristoffel (Q S) (G S) z a i j) p := by
  have iQ (i j : OrbitSlot) : DifferentiableAt ℝ (fun z => (Q S z)⁻¹ i j) p :=
    (inverse_entry_derivative (Q S) ((regularBlocks S).q_inv p hp)
      ((regularBlocks S).q_diff p hp) 0 i j).1
  have iG (i j : OrbitSlot) : DifferentiableAt ℝ (fun z => (G S z)⁻¹ i j) p :=
    (inverse_entry_derivative (G S) ((regularBlocks S).g_inv p hp)
      ((regularBlocks S).g_diff p hp) 0 i j).1
  have dQ (a i j : OrbitSlot) : DifferentiableAt ℝ (fun z=>firstBlock (Q S) z a i j) p :=
    (first_smooth (Q_smooth S) a i j).differentiable (by simp) p
  have dG (a i j : OrbitSlot) : DifferentiableAt ℝ (fun z=>firstBlock (G S) z a i j) p :=
    (first_smooth (G_smooth S) a i j).differentiable (by simp) p
  cases a <;> cases i <;> cases j <;>
    simp only [orbitChristoffel]
  all_goals first
    | exact (HasFDerivAt.fun_sum (fun k _=>((iQ _ k).mul (((dQ _ _ k).add (dQ _ _ k)).sub (dQ k _ _))).hasFDerivAt)).differentiableAt.const_mul _
    | exact (HasFDerivAt.fun_sum (fun k _=>((iQ _ k).mul (dG k _ _)).hasFDerivAt)).differentiableAt.const_mul _
    | exact (HasFDerivAt.fun_sum (fun k _=>((iG _ k).mul (dG _ _ k)).hasFDerivAt)).differentiableAt.const_mul _
    | exact differentiableAt_const _

private theorem cyclic_rate (S : Fields) {p : OrbitPlane} (hp : p∈Exterior)
    (a b i j : OrbitSlot) :
    orbD a (fun z=>orbitChristoffel (Q S) (G S) z (.inl b) (.inr i) (.inr j)) p =
      cyclicCoefficientRate (Q S p)⁻¹ (firstBlock (Q S) p) (firstBlock (G S) p)
        (secondBlock (G S) p) i j (.inl a) (.inl b) := by
  let A (m : OrbitSlot) (z : OrbitPlane) := (Q S z)⁻¹ b m
  let B (m : OrbitSlot) (z : OrbitPlane) := firstBlock (G S) z m i j
  let P (m : OrbitSlot) : OrbitPlane → ℝ := fun z => A m z * B m z
  let SumP : OrbitPlane → ℝ := fun z => ∑ m : OrbitSlot, P m z
  have hA (m : OrbitSlot) : DifferentiableAt ℝ (A m) p :=
    (inverse_entry_derivative (Q S) ((regularBlocks S).q_inv p hp)
      ((regularBlocks S).q_diff p hp) a b m).1
  have hB (m : OrbitSlot) : DifferentiableAt ℝ (B m) p :=
    (first_smooth (G_smooth S) m i j).differentiable (by simp) p
  have hP (m : OrbitSlot) : DifferentiableAt ℝ (P m) p := (hA m).mul (hB m)
  have hS : DifferentiableAt ℝ SumP p :=
    (HasFDerivAt.fun_sum fun m _ => (hP m).hasFDerivAt).differentiableAt
  change fderiv ℝ (fun v => -(1/2:ℝ) * SumP v) p (planarBasis a) = _
  rw [(hS.hasFDerivAt.const_mul (-(1/2:ℝ))).fderiv]
  change -(1/2:ℝ) * (fderiv ℝ SumP p) (planarBasis a) = _
  unfold SumP
  rw [fderiv_fun_sum (fun m _ => hP m),_root_.sum_apply]
  change -(1/2:ℝ) * (∑ m : OrbitSlot, (fderiv ℝ (P m) p) (planarBasis a)) = _
  unfold cyclicCoefficientRate
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  unfold P
  rw [fderiv_fun_mul (hA m) (hB m)]
  change A m p * (fderiv ℝ (B m) p) (planarBasis a) +
      B m p * (fderiv ℝ (A m) p) (planarBasis a) = _
  rw [(inverse_entry_derivative (Q S) ((regularBlocks S).q_inv p hp)
      ((regularBlocks S).q_diff p hp) a b m).2]
  change (Q S p)⁻¹ b m * secondBlock (G S) p a m i j +
    firstBlock (G S) p m i j * -((Q S p)⁻¹ * firstBlock (Q S) p a * (Q S p)⁻¹) b m = _
  ring

private theorem C_cyclic_symm (S : Fields) (p : OrbitPlane) (a : CircularSlot)
    (i j : OrbitSlot) :
    orbitChristoffel (Q S) (G S) p a (.inr i) (.inr j) =
      orbitChristoffel (Q S) (G S) p a (.inr j) (.inr i) := by
  cases a with
  | inr a => rfl
  | inl a =>
    change -(1/2:ℝ)* (∑ b : OrbitSlot, (Q S p)⁻¹ a b*firstBlock (G S) p b i j) =
      -(1/2:ℝ)* (∑ b : OrbitSlot, (Q S p)⁻¹ a b*firstBlock (G S) p b j i)
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    rw [firstG S p b]
    fin_cases i <;> fin_cases j <;> rfl

private theorem secondG (S : Fields) (p : OrbitPlane) (a b : OrbitSlot) :
    secondBlock (G S) p a b =
      ddGram (S.U p) (S.V p) (S.drag p)
        (fun a=>orbD a S.U p) (fun a=>orbD a S.V p) (fun a=>orbD a S.drag p)
        (fun a b=>orbDD a b S.U p) (fun a b=>orbDD a b S.V p) (fun a b=>orbDD a b S.drag p) a b := by
  ext i j
  change orbDD a b (fun z=>G S z i j) p = _
  fin_cases i <;> fin_cases j
  · change orbDD a b (fun z=>S.V z^2) p = 2*orbD a S.V p*orbD b S.V p+2*S.V p*orbDD a b S.V p
    exact orbDD_sq (S.V_smooth) p a b
  · change orbDD a b (fun z=>-(S.V z^2*S.drag z)) p = _
    rw [orbDD_neg (((S.V_smooth).pow 2).mul S.drag_smooth),
      orbDD_mul ((S.V_smooth).pow 2) S.drag_smooth,orbDD_sq (S.V_smooth),
      orbD_pow (S.V_smooth) 2,orbD_pow (S.V_smooth) 2]
    change -_ = -_
    congr 1
    norm_num
  · change orbDD a b (fun z=>-(S.V z^2*S.drag z)) p = _
    rw [orbDD_neg (((S.V_smooth).pow 2).mul S.drag_smooth),
      orbDD_mul ((S.V_smooth).pow 2) S.drag_smooth,orbDD_sq (S.V_smooth),
      orbD_pow (S.V_smooth) 2,orbD_pow (S.V_smooth) 2]
    change -_ = -_
    congr 1
    norm_num
  · change orbDD a b (fun z=>S.V z^2*S.drag z^2-S.U z^2) p = _
    rw [orbDD_sub (((S.V_smooth).pow 2).mul (S.drag_smooth.pow 2)) ((S.U_smooth).pow 2),
      orbDD_mul ((S.V_smooth).pow 2) (S.drag_smooth.pow 2),orbDD_sq (S.V_smooth),
      orbDD_sq S.drag_smooth,orbDD_sq (S.U_smooth),
      orbD_pow (S.V_smooth) 2,orbD_pow (S.V_smooth) 2,
      orbD_pow S.drag_smooth 2,orbD_pow S.drag_smooth 2]
    dsimp only [ddGram,Ernst.CircularNative.sym2]
    change _ = (2*orbD a S.V p*orbD b S.V p+2*S.V p*orbDD a b S.V p)*S.drag p^2+
      2*S.V p*orbD b S.V p*(2*S.drag p*orbD a S.drag p)+
      2*S.V p*orbD a S.V p*(2*S.drag p*orbD b S.drag p)+
      S.V p^2*(2*orbD a S.drag p*orbD b S.drag p+2*S.drag p*orbDD a b S.drag p)-
      (2*orbD a S.U p*orbD b S.U p+2*S.U p*orbDD a b S.U p)
    norm_num

/-- The actual cyclic entries, before imposing any field equations. -/
theorem cyclic_ricci (S : Fields) (q : Vec4) (hp : orbitProj q ∈ Exterior)
    (i j : OrbitSlot) :
    ricCyclic (Q S (orbitProj q))⁻¹ (G S (orbitProj q))⁻¹
      (firstBlock (Q S) (orbitProj q)) (firstBlock (G S) (orbitProj q))
      (secondBlock (G S) (orbitProj q)) i j =
    ricci4 (blockLift (Q S) (G S)) q (slotIndex (.inr i)) (slotIndex (.inr j)) := by
  rw [orbit_ricci (Q S) (G S) (regularBlocks S) q hp
    (fun a b c => orbit_symbol_diff S hp a b c)]
  let p := orbitProj q
  change ricCyclic (Q S p)⁻¹ (G S p)⁻¹ (firstBlock (Q S) p)
    (firstBlock (G S) p) (secondBlock (G S) p) i j = _
  unfold ricCyclic
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have rate : slotD a (fun z => orbitChristoffel (Q S) (G S) z a (.inr j) (.inr i)) p =
      cyclicCoefficientRate (Q S p)⁻¹ (firstBlock (Q S) p) (firstBlock (G S) p)
        (secondBlock (G S) p) i j a a := by
    rw [show (fun z=>orbitChristoffel (Q S) (G S) z a (.inr j) (.inr i)) =
      (fun z=>orbitChristoffel (Q S) (G S) z a (.inr i) (.inr j)) from
        funext (fun z=>C_cyclic_symm S z a j i)]
    cases a with
    | inl a => exact cyclic_rate S hp a a i j
    | inr a => rfl
  rw [←rate]
  rw [show slotD (.inr j) (fun z => orbitChristoffel (Q S) (G S) z a a (.inr i)) p = 0 from rfl,sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  change orbitChristoffel (Q S) (G S) p a a b * orbitChristoffel (Q S) (G S) p b (.inr i) (.inr j) -
    orbitChristoffel (Q S) (G S) p a (.inr j) b * orbitChristoffel (Q S) (G S) p b a (.inr i) = _
  rw [C_cyclic_symm S p b i j]


/-- The three independent cyclic equations imply all four raw cyclic
Ricci entries. Symmetry of the explicit jet supplies the reversed entry. -/
theorem cyclic_ricci_of_reduced (S : Fields) (Λ : ℝ) (q : Vec4)
    (hp : orbitProj q ∈ Exterior)
    (hV : lap S.μ S.V (orbitProj q)+dot S.μ S.U S.V (orbitProj q)/S.U (orbitProj q)+
      S.V (orbitProj q)^3/(2*S.U (orbitProj q)^2)*dot S.μ S.drag S.drag (orbitProj q)+
      Λ*Real.exp (2*S.a (orbitProj q))*S.V (orbitProj q)=0)
    (hω : lap S.μ S.drag (orbitProj q)+3*dot S.μ S.V S.drag (orbitProj q)/S.V (orbitProj q)-
      dot S.μ S.U S.drag (orbitProj q)/S.U (orbitProj q)=0)
    (hU : lap S.μ S.U (orbitProj q)+dot S.μ S.U S.V (orbitProj q)/S.V (orbitProj q)-
      S.V (orbitProj q)^2/(2*S.U (orbitProj q))*dot S.μ S.drag S.drag (orbitProj q)+
      Λ*Real.exp (2*S.a (orbitProj q))*S.U (orbitProj q)=0)
    (i j : OrbitSlot) :
    ricci4 (blockLift (Q S) (G S)) q (slotIndex (.inr i)) (slotIndex (.inr j)) =
      Λ * G S (orbitProj q) i j := by
  let p := orbitProj q
  change p ∈ Exterior at hp
  let R := cyclicJet S.μ (Real.exp (2*S.a p)) (S.U p) (S.V p) (S.drag p)
    (fun a=>orbD a S.a p) (fun a=>orbD a S.U p) (fun a=>orbD a S.V p)
    (fun a=>orbD a S.drag p) (fun a b=>orbDD a b S.U p)
    (fun a b=>orbDD a b S.V p) (fun a b=>orbDD a b S.drag p)
  have E (i j : OrbitSlot) :
      R i j = ricci4 (blockLift (Q S) (G S)) q (slotIndex (.inr i)) (slotIndex (.inr j)) := by
    unfold R cyclicJet
    rw [←Q_inv S p,←G_inv S hp,←funext (firstQ S p),←funext (firstG S p),
      ←funext (fun a=>funext (secondG S p a))]
    exact cyclic_ricci S q hp i j
  obtain ⟨eqV,eqw,eqU⟩ := cyclicJet_eqs S.μ (Real.exp (2*S.a p))
    (S.U p) (S.V p) (S.drag p)
    (fun a=>orbD a S.a p) (fun a=>orbD a S.U p) (fun a=>orbD a S.V p)
    (fun a=>orbD a S.drag p) (fun a b=>orbDD a b S.U p)
    (fun a b=>orbDD a b S.V p) (fun a b=>orbDD a b S.drag p)
    S.μ_pos.ne' (Real.exp_pos _).ne' (S.U_pos hp).ne' (S.V_pos hp).ne'
  change R 0 0 = -((Real.exp (2*S.a p))⁻¹*S.V p)*(
    lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+
    S.V p^3/(2*S.U p^2)*dot S.μ S.drag S.drag p) at eqV
  change R 0 1+S.drag p*R 0 0 = (Real.exp (2*S.a p))⁻¹*S.V p^2/2*(
    lap S.μ S.drag p+3*dot S.μ S.V S.drag p/S.V p-dot S.μ S.U S.drag p/S.U p) at eqw
  change R 1 1+2*S.drag p*R 0 1+S.drag p^2*R 0 0 =
    (Real.exp (2*S.a p))⁻¹*S.U p*(
      lap S.μ S.U p+dot S.μ S.U S.V p/S.V p-
      S.V p^2/(2*S.U p)*dot S.μ S.drag S.drag p) at eqU
  have R00 : R 0 0 = Λ*S.V p^2 := by
    have HV : lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+
        S.V p^3/(2*S.U p^2)*dot S.μ S.drag S.drag p =
        -(Λ*Real.exp (2*S.a p)*S.V p) := by linarith only [hV]
    rw [eqV,HV]
    field_simp [Real.exp_ne_zero _]
  have R01 : R 0 1 = -(Λ*S.V p^2*S.drag p) := by
    change lap S.μ S.drag p+3*dot S.μ S.V S.drag p/S.V p-dot S.μ S.U S.drag p/S.U p=0 at hω
    rw [hω,mul_zero,R00] at eqw
    linarith only [eqw]
  have R11 : R 1 1 = Λ*(S.V p^2*S.drag p^2-S.U p^2) := by
    have HU : lap S.μ S.U p+dot S.μ S.U S.V p/S.V p-
        S.V p^2/(2*S.U p)*dot S.μ S.drag S.drag p =
        -(Λ*Real.exp (2*S.a p)*S.U p) := by linarith only [hU]
    rw [HU,R00,R01] at eqU
    have eq : (Real.exp (2*S.a p))⁻¹*S.U p*(-(Λ*Real.exp (2*S.a p)*S.U p)) = -(Λ*S.U p^2) := by
      field_simp [Real.exp_ne_zero _]
    rw [eq] at eqU
    linear_combination eqU
  -- The cyclic jet is symmetric because the smooth Gram entries and
  -- their two derivative levels are symmetric in the cyclic slots.
  have Rs : R 1 0 = R 0 1 := by
    unfold R cyclicJet ddGram
    simp [ricCyclic,cyclicCoefficientRate,blockSymbol,Fintype.sum_sum_type,
      Fin.sum_univ_two,Matrix.mul_apply,Ernst.CircularNative.sym2]
    ring
  rw [←E]
  fin_cases i <;> fin_cases j
  · exact R00
  · change R 0 1=Λ*(-(S.V p^2*S.drag p))
    rw [R01];ring
  · change R 1 0=Λ*(-(S.V p^2*S.drag p))
    rw [Rs,R01];ring
  · exact R11

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular.OffShell
