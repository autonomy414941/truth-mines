module

public import TruthMines.Results.RingSpinMoments.PlaneTensor
import Mathlib.Tactic.Ring

/-! Radial and angular evaluations of the two Cartesian blocks. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable (l h j k m c : FieldFn)

lemma pair_radial (v : Moving) :
    evaluate (block l h j k m c) coord v =
      (l+Kelvin.w*j+(t-Kelvin.w)*m) * r₁ v +
      (h-(t-Kelvin.w)*k+Kelvin.w*m) * r₂ v := by
  rw [bilinear]
  simp only [r₁,r₂,o₁,o₂,t,Kelvin.w,Fin.sum_univ_four]
  ring

lemma plane_both :
    evaluate (block l h j k m c) coord coord =
      Kelvin.w*(l+Kelvin.w*j)+(t-Kelvin.w)*(h-(t-Kelvin.w)*k)+
        2*Kelvin.w*(t-Kelvin.w)*m := by
  rw [pair_radial]
  have h1 : r₁ coord = Kelvin.w := by simp [r₁,Kelvin.w,pow_two]
  have h2 : r₂ coord = t-Kelvin.w := by
    simp only [r₂,t,Kelvin.w,Fin.sum_univ_four]
    ring
  rw [h1,h2]
  ring

lemma plane_first :
    evaluate (block l h j k m c) coord radialOne =
      Kelvin.w*(l+Kelvin.w*j+(t-Kelvin.w)*m) := by
  rw [pair_radial]
  simp [r₁,r₂,radialOne,Kelvin.w,pow_two,mul_comm]

lemma ortho (s : ℂ) :
    evaluate (block l h j k m c) coord (angular s) = 0 := by
  rw [pair_radial]
  simp [r₁,r₂,angular,Algebra.smul_def]
  ring

lemma plane_angles (s : ℂ) :
    let a := algebraMap ℂ FieldFn s
    evaluate (block l h j k m c) (angular s) (angular s) =
      Kelvin.w*l+a^2*(t-Kelvin.w)*h+2*a*Kelvin.w*(t-Kelvin.w)*c := by
  dsimp only
  rw [bilinear]
  simp [r₁,r₂,o₁,o₂,angular,Algebra.smul_def,t,Kelvin.w,Fin.sum_univ_four]
  ring

def squareBlock (a b d : FieldFn) : MatFn :=
  block (Kelvin.w*a) ((t-Kelvin.w)*b) (-a) b 0 (-d)

lemma square_drops (a b d : FieldFn) (v : Moving) :
    evaluate (squareBlock a b d) coord v = 0 := by
  rw [squareBlock,pair_radial]
  ring

lemma square_angles (u v d : FieldFn) (s : ℂ) :
    let a := algebraMap ℂ FieldFn s
    evaluate (squareBlock u v d) (angular s) (angular s) =
      Kelvin.w^2*u + a^2*(t-Kelvin.w)^2*v - 2*a*Kelvin.w*(t-Kelvin.w)*d := by
  rw [squareBlock,plane_angles]
  dsimp only
  ring

end Chart

end TruthMines.Results.RingSpinMoments
