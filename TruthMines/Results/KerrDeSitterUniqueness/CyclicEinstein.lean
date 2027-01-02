module

public import TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlockCalculus

public import TruthMines.Results.KerrDeSitterUniqueness.PhysicalBlockJets
import Mathlib.Tactic

/-! # Einstein residuals of the actual cyclic entries

The weighted frame-dragging equation and the two scalar norm
equations follow from the three cyclic entries of the frozen Ricci
hypothesis. The two derivative levels are those of the actual metric. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlock
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

theorem orbit_symbol_diff (S : Space) {p : OrbitPlane} (hp : p∈Exterior)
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
    simp only [orbitChristoffel,blockSymbol]
  all_goals first
    | exact (HasFDerivAt.fun_sum (fun k _=>((iQ _ k).mul (((dQ _ _ k).add (dQ _ _ k)).sub (dQ k _ _))).hasFDerivAt)).differentiableAt.const_mul _
    | exact (HasFDerivAt.fun_sum (fun k _=>((iQ _ k).mul (dG k _ _)).hasFDerivAt)).differentiableAt.const_mul _
    | exact (HasFDerivAt.fun_sum (fun k _=>((iG _ k).mul (dG _ _ k)).hasFDerivAt)).differentiableAt.const_mul _
    | exact differentiableAt_const _

private theorem cyclic_rate (S : Space) {p : OrbitPlane} (hp : p∈Exterior)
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

private theorem C_cyclic_symm (S : Space) (p : OrbitPlane) (a : CircularSlot)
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

theorem cyclic_einstein (S : Space) {p : OrbitPlane} (hp : p∈Exterior) (i j : OrbitSlot) :
    ricCyclic (Q S p)⁻¹ (G S p)⁻¹ (firstBlock (Q S) p) (firstBlock (G S) p)
      (secondBlock (G S) p) i j = S.Λ * G S p i j := by
  let q := orbitSample p
  have hq : q ∈ exteriorRectDomain4 := hp
  have r₀ := S.einstein_de_sitter q hq (slotIndex (.inr i)) (slotIndex (.inr j))
  change ricci4 S.metric4 q (slotIndex (.inr i)) (slotIndex (.inr j)) =
    S.Λ*S.metric4 q (slotIndex (.inr i)) (slotIndex (.inr j)) at r₀
  have projEq : orbitProj q = p := orbitProj_sample p
  have R := orbit_ricci (Q S) (G S) (regularBlocks S) q
    (by rw [projEq]; exact hp) (fun a b c=>by rw [projEq]; exact orbit_symbol_diff S hp a b c)
    (.inr i) (.inr j)
  rw [projEq] at R
  rw [metric_eq S,R] at r₀
  have E : blockLift (Q S) (G S) q (slotIndex (.inr i)) (slotIndex (.inr j)) =
      G S p i j := by
    simp [blockLift,Matrix.submatrix_apply,q,orbitSample]
  rw [E] at r₀
  rw [←r₀]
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

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
