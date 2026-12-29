module
public import TruthMines.Results.MyersPerryRigidity.PalatiniDirectional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Terms killed by restriction to tangential slots. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Palatini
/-- A tensor whose first slot vanishes in a given direction. -/
def Kills (u : Vec5) (A : I → I → ℝ) : Prop := ∀ j, (∑ i, A i j * u i) = 0

namespace Kills
variable {A B : I → I → ℝ} {u v : Vec5} {s : Scalar} {x : Vec5}

theorem add (a : Kills u A) (b : Kills u B) : Kills u (fun i j => A i j + B i j) := by
  intro j
  simp only [add_mul,Finset.sum_add_distrib,a j,b j,add_zero]

theorem sub (a : Kills u A) (b : Kills u B) : Kills u (fun i j => A i j - B i j) := by
  intro j
  simp only [sub_mul,Finset.sum_sub_distrib,a j,b j,sub_zero]

theorem normal (h : fderiv ℝ s x u = 0) (v : I → ℝ) :
    Kills u (fun i j => pderiv5 i s x * v j) := by
  intro j
  rw [evaluate] at h
  simp only [mul_right_comm _ (v j),← Finset.sum_mul,mul_comm (pderiv5 _ s x) (u _),h,zero_mul]

theorem test_left (a : Kills u A) (v : Vec5) : bilinForm5 (of A) u v = 0 := by
  unfold bilinForm5
  rw [Finset.sum_comm]
  simp only [of_apply,← Finset.sum_mul,a _,zero_mul,Finset.sum_const_zero]

theorem test_right (a : Kills v A) (u : Vec5) :
    bilinForm5 (of (fun i j => A j i)) u v = 0 := by
  rw [← a.test_left u]
  unfold bilinForm5
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [of_apply]; ring

theorem split {M N : Matrix I I ℝ} (ha : Kills u A) (hb : Kills v B)
    (he : ∀ i j, M i j = N i j + A i j + B j i) :
    bilinForm5 M u v = bilinForm5 N u v := by
  have ha' := ha.test_left v
  have hb' := hb.test_right u
  simp only [bilinForm5,of_apply] at ha' hb'
  simp only [bilinForm5,he,add_mul,Finset.sum_add_distrib,ha',hb',add_zero]

end Kills

variable {s : Scalar} {x : Vec5} {m H : Sym2Field5} {Z : VecField5} {U : Set Vec5}

theorem contracted (M : Patch m U) (hx : x ∈ U) (s : Scalar) (H : Sym2Field5) (i j : I) :
    contract s (changeConn m H) x i j =
      mixed m H (vector m s) x i j + mixed m H (vector m s) x j i -
      drift m H (vector m s) x i j - pderiv5 i s x * (∑ a, changeConn m H x a a j) := by
  rw [contract,of_apply,Finset.sum_sub_distrib,← Finset.mul_sum]
  refine congrArg (· - pderiv5 i s x * (∑ a, changeConn m H x a a j)) ?_
  change (∑ a, pderiv5 a s x * changeConn m H x a i j) =
    (∑ b, grad m s x b * covDerivSym2_5 m H x i j b) +
    (∑ b, grad m s x b * covDerivSym2_5 m H x j i b) -
    (∑ b, grad m s x b * covDerivSym2_5 m H x b i j)
  simp only [changeConn,grad,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [inv_symm M hx b a]
  ring

theorem motion_pair (m H : Sym2Field5) (hz : DifferentiableAt ℝ Z x) (u : Vec5) (j : I) :
    (∑ i, motion m H Z x i j * u i) = bilinForm5 (H x) (basisVec5 j) (LC.nabla m Z x u) := by
  rw [LC.at_left,LC.along m hz]
  change _ = ∑ a, H x j a * ∑ i, u i * covDerivVec10_5 m Z x i a
  simp only [motion,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mixed_pair (M : Patch m U) (hx : x ∈ U) (h : Smooth2 U H) (hz : ContDiffOn ℝ ∞ Z U)
    (h₀ : ∀ j, slot H Z x j = 0) (u : Vec5) (j : I) :
    (∑ i, (mixed m H Z x i j + motion m H Z x i j) * u i) =
      fderiv ℝ (fun y => slot H Z y j) x u := by
  simp only [along_slot M hx h hz,h₀,mul_zero,Finset.sum_const_zero,sub_zero,evaluate]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Palatini

end TruthMines.Results.MyersPerryRigidity
