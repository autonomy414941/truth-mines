/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingTensorWave5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostConnectionDerivative5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

lemma frameDirectional_add5 (B : Sym2Field5) {f g : Vec5→ℝ} {x : Vec5}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 5) :
    frameDirectional5 B (fun z=>f z+g z) x a=frameDirectional5 B f x a+frameDirectional5 B g x a := by
  unfold frameDirectional5
  simp_rw [pderiv5_add hf hg,mul_add,Finset.sum_add_distrib]

lemma frameDirectional_sub5 (B : Sym2Field5) {f g : Vec5→ℝ} {x : Vec5}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 5) :
    frameDirectional5 B (fun z=>f z-g z) x a=frameDirectional5 B f x a-frameDirectional5 B g x a := by
  unfold frameDirectional5
  simp_rw [pderiv5_sub hf hg,mul_sub,Finset.sum_sub_distrib]

lemma frameDirectional_mul5 (B : Sym2Field5) {f g : Vec5→ℝ} {x : Vec5}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 5) :
    frameDirectional5 B (fun z=>f z*g z) x a=
      frameDirectional5 B f x a*g x+f x*frameDirectional5 B g x a := by
  unfold frameDirectional5
  simp_rw [pderiv5_mul hf hg,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _=>by ring

lemma frameDirectional_sum5 {ι : Type*} (B : Sym2Field5) (s : Finset ι)
    {f : ι→Vec5→ℝ} {x : Vec5} (hf : ∀ i∈s,DifferentiableAt ℝ (f i) x) (a : Fin 5) :
    frameDirectional5 B (fun z=>∑ i∈s,f i z) x a=∑ i∈s,frameDirectional5 B (f i) x a := by
  unfold frameDirectional5
  simp_rw [pderiv5_sum s hf,Finset.mul_sum]
  exact Finset.sum_comm

lemma frameSlotAction_add5 {n : ℕ} (C : Matrix (Fin 5) (Fin 5) ℝ)
    (t u : Fin 5→(Fin n→Fin 5)→ℝ) (k : Fin 5) (i : Fin n→Fin 5) :
    frameSlotAction5 C (fun r j=>t r j+u r j) k i=
      frameSlotAction5 C t k i+frameSlotAction5 C u k i := by
  unfold frameSlotAction5
  simp only [mul_add,Finset.sum_add_distrib]
  ring

lemma frameSlotAction_smooth5 {n : ℕ} {U : Set Vec5} {C : Sym2Field5}
    {t : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hC : ∀ i j,ContDiffOn ℝ ∞ (fun z=>C z i j) U)
    (ht : ∀ k i,ContDiffOn ℝ ∞ (fun z=>t z k i) U) (k : Fin 5) (i : Fin n→Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>frameSlotAction5 (C z) (t z) k i) U := by
  unfold frameSlotAction5
  exact (ContDiffOn.sum fun s _=>(hC k s).mul (ht s i)).sub
    (ContDiffOn.sum fun l _=>ContDiffOn.sum fun s _=>(hC s (i l)).mul (ht k _))

/-- Leibniz rule for the ordinary frame derivative of the connection
action on every native mixed tensor slot. -/
lemma frameSlotAction_directional5 {n : ℕ} (B : Sym2Field5) {C : Sym2Field5}
    {t : Vec5→Fin 5→(Fin n→Fin 5)→ℝ} {x : Vec5}
    (hC : ∀ i j,DifferentiableAt ℝ (fun z=>C z i j) x)
    (ht : ∀ k i,DifferentiableAt ℝ (fun z=>t z k i) x)
    (a k : Fin 5) (i : Fin n→Fin 5) :
    frameDirectional5 B (fun z=>frameSlotAction5 (C z) (t z) k i) x a=
      frameSlotAction5 (fun r s=>frameDirectional5 B (fun z=>C z r s) x a) (t x) k i+
      frameSlotAction5 (C x) (fun r j=>frameDirectional5 B (fun z=>t z r j) x a) k i := by
  unfold frameSlotAction5
  rw [frameDirectional_sub5 B (DifferentiableAt.fun_sum fun s _=>(hC k s).fun_mul (ht s i))
    (DifferentiableAt.fun_sum fun l _=>DifferentiableAt.fun_sum fun s _=>(hC s (i l)).fun_mul (ht k _))]
  simp_rw [frameDirectional_sum5 B univ (fun s _=>(hC k s).fun_mul (ht s i)),
    frameDirectional_sum5 B univ (fun l _=>DifferentiableAt.fun_sum fun s _=>(hC s (i l)).fun_mul (ht k _))]
  have he (l : Fin n) := frameDirectional_sum5 B (univ : Finset (Fin 5)) (fun s _=>(hC s (i l)).fun_mul (ht k (Function.update i l s))) a
  simp_rw [he,frameDirectional_mul5 B (hC _ _) (ht _ _),Finset.sum_add_distrib]
  ring

def frameDirectionalTensor5 {n : ℕ} (B : Sym2Field5)
    (t : Vec5→Fin 5→(Fin n→Fin 5)→ℝ) (x : Vec5) (a : Fin 5) :
    Fin 5→(Fin n→Fin 5)→ℝ := fun k i=>frameDirectional5 B (fun z=>t z k i) x a

def frameConnectionDirectional5 (g B : Sym2Field5) (x : Vec5) (a b : Fin 5) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun k j=>frameDirectional5 B (fun z=>movingFrameConnection5 g B z b k j) x a

def frameTensorWaveError5 {n : ℕ} (g B : Sym2Field5)
    (t : Vec5→Fin 5→(Fin n→Fin 5)→ℝ) (x : Vec5) (a b k : Fin 5) (i : Fin n→Fin 5) : ℝ :=
  let C:=movingFrameConnection5 g B x
  let d:=frameDirectionalTensor5 B t x
  frameSlotAction5 (frameConnectionDirectional5 g B x a b) (t x) k i+
  frameSlotAction5 (C b) (d a) k i+
  frameSlotAction5 (C a) (d b) k i+
  frameSlotAction5 (C a) (frameSlotAction5 (C b) (t x)) k i-
  ∑ s : Fin 5,C a s b*frameSlotAction5 (C s) (t x) k i

/-- The actual second covariant tensor derivative splits into the
component scalar Hessian and an explicitly derivative-loss-free
first-order/zeroth-order connection action. -/
theorem movingFrameSecondDerivative_error5 {n : ℕ} {U : Set Vec5} (hu : IsOpen U) (g : Sym2Field5)
    {B : Sym2Field5} {t : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U)
    (hC : ∀ a i j,ContDiffOn ℝ ∞ (fun z=>movingFrameConnection5 g B z a i j) U)
    (ht : ∀ k i,ContDiffOn ℝ ∞ (fun z=>t z k i) U)
    {x : Vec5} (hx : x∈U) (a b k : Fin 5) (i : Fin n→Fin 5) :
    movingFrameCovDerivative5 g B (movingFrameCovDerivative5 g B t) x k (Fin.cons a (Fin.cons b i))=
      (frameDirectional5 B (fun z=>frameDirectional5 B (fun z=>t z k i) z b) x a-
        ∑ s : Fin 5,movingFrameConnection5 g B x a s b*frameDirectional5 B (fun z=>t z k i) x s)+
      frameTensorWaveError5 g B t x a b k i := by
  have hD : ContDiffOn ℝ ∞ (fun z=>frameDirectional5 B (fun z=>t z k i) z b) U := by
    unfold frameDirectional5
    exact ContDiffOn.sum fun p _=>(hB p b).mul (contDiffOn_pderiv5_of_isOpen hu (ht k i) p)
  have hs:=frameSlotAction_smooth5 (hC b) ht k i
  have hCi (a i j : Fin 5) := ((hC a i j).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hti (k : Fin 5) (i : Fin n→Fin 5) := ((ht k i).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  rw [movingFrameSecondDerivative_cons5]
  simp only [movingFrameCovDerivative_cons5]
  rw [frameDirectional_add5 B ((hD.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp))
    ((hs.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)),
    frameSlotAction_directional5 B (hCi b) hti,frameSlotAction_add5]
  unfold frameTensorWaveError5 frameConnectionDirectional5 frameDirectionalTensor5
  simp only [mul_add,Finset.sum_add_distrib]
  ring

lemma frameSlotAction_bound5 {n : ℕ} (C : Matrix (Fin 5) (Fin 5) ℝ)
    (t : Fin 5→(Fin n→Fin 5)→ℝ) {c d : ℝ} (hc : 0≤c)
    (hC : ∀ i j,|C i j|≤c) (ht : ∀ k i,|t k i|≤d) (k : Fin 5) (i : Fin n→Fin 5) :
    |frameSlotAction5 C t k i|≤(5:ℝ)*(n+1)*c*d := by
  unfold frameSlotAction5
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have h (i j k : Fin 5) (l : Fin n→Fin 5) : |C i j*t k l|≤c*d := by
    rw [abs_mul]
    exact mul_le_mul (hC i j) (ht k l) (abs_nonneg _) hc
  have h₁ : |∑ s : Fin 5,C k s*t s i|≤5*c*d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ _ : Fin 5,c*d := Finset.sum_le_sum fun s _=>h k s s i
      _ = _ := by simp [mul_assoc]
  have h₂ : |∑ l : Fin n,∑ s : Fin 5,C s (i l)*t k (Function.update i l s)|≤(n:ℝ)*5*c*d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ _ : Fin n,5*c*d := Finset.sum_le_sum fun l _=>by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _≤∑ _ : Fin 5,c*d := Finset.sum_le_sum fun s _=>h s (i l) k (Function.update i l s)
          _ = _ := by simp [mul_assoc]
      _ = _ := by simp [mul_assoc]
  nlinarith only [h₁,h₂]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
