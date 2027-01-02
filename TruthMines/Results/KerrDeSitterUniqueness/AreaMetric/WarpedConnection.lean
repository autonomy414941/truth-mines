module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaRicci
import Mathlib.Tactic

/-! # Levi-Civita symbols of the full area metric

The extra summand is a genuine angular coordinate, not a second copy of
the orbit plane. Derivatives in this coordinate vanish for the displayed
metric coefficients, which are independent of the angular variable. -/
@[expose] public noncomputable section
open Filter Set
open scoped Matrix Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedChart

abbrev Slot := OrbitSlot ⊕ Unit

def entry (Q : OrbitPlane→OrbitMatrix) (ρ : OrbitPlane→ℝ) (y : OrbitPlane) : Matrix Slot Slot ℝ :=
  Matrix.fromBlocks (Q y) 0 0 (Matrix.of (fun _ _ : Unit => (ρ y)^2))

def inverseEntry (Q : OrbitPlane→OrbitMatrix) (ρ : OrbitPlane→ℝ) (y : OrbitPlane) : Matrix Slot Slot ℝ :=
  Matrix.fromBlocks (Q y)⁻¹ 0 0 (Matrix.of (fun _ _ : Unit => ((ρ y)^2)⁻¹))

theorem inverseEntry_eq {Q : OrbitPlane→OrbitMatrix} {ρ : OrbitPlane→ℝ} {y : OrbitPlane}
    (hQ : IsUnit (Q y).det) (hρ : ρ y≠0) : inverseEntry Q ρ y = (entry Q ρ y)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [inverseEntry,entry,Matrix.fromBlocks_multiply,Matrix.nonsing_inv_mul _ hQ]
  ext i j
  cases i with
  | inl i => cases j <;> simp [Matrix.one_apply]
  | inr i => cases j <;> simp [Matrix.one_apply,Matrix.mul_apply,hρ]

/-- Derivative of an orbit pullback in a coordinate of the warped space. -/
def rate : Slot → (OrbitPlane→ℝ) → OrbitPlane → ℝ
  | .inl i,f,p => orbitD i f p
  | .inr _,_,_ => 0

/-- The Koszul formula from the actual matrix and its inverse. -/
def koszul (Q : OrbitPlane→OrbitMatrix) (ρ : OrbitPlane→ℝ) (p : OrbitPlane) (a b c : Slot) : ℝ :=
  (1/2:ℝ)*∑ k, inverseEntry Q ρ p a k *
    (rate b (fun y=>entry Q ρ y c k) p + rate c (fun y=>entry Q ρ y b k) p -
      rate k (fun y=>entry Q ρ y b c) p)

def radiusUpper (Q : OrbitPlane→OrbitMatrix) (ρ : OrbitPlane→ℝ) (p : OrbitPlane) (a : OrbitSlot) : ℝ :=
  -ρ p*(∑ b,(Q p)⁻¹ a b*orbitD b ρ p)

def connection (Q : OrbitPlane→OrbitMatrix) (ρ : OrbitPlane→ℝ) (p : OrbitPlane) : Slot → Slot → Slot → ℝ
  | .inl a,.inl b,.inl c => horizontalΓ Q p a b c
  | .inl a,.inr _,.inr _ => radiusUpper Q ρ p a
  | .inr _,.inl b,.inr _ => orbitD b ρ p/ρ p
  | .inr _,.inr _,.inl c => orbitD c ρ p/ρ p
  | _,_,_ => 0

private theorem orbitD_zero (b : OrbitSlot) (p : OrbitPlane) : orbitD b (fun _=>0) p=0 :=
  directional_const 0

theorem koszul_eq {Q : OrbitPlane→OrbitMatrix} {ρ : OrbitPlane→ℝ} {p : OrbitPlane}
    (h : DifferentiableAt ℝ ρ p) (nh : ρ p≠0) (a b c : Slot) :
    koszul Q ρ p a b c = connection Q ρ p a b c := by
  have ds (i : OrbitSlot) : orbitD i (fun y=>ρ y ^ 2) p=2*ρ p*orbitD i ρ p := by
    change directional (planarBasis i) _ p=_
    simp_rw [pow_two]
    rw [directional_mul_real (planarBasis i) h h]
    change orbitD i ρ p*ρ p+ρ p*orbitD i ρ p=_
    ring
  have ds' (i : OrbitSlot) : (fderiv ℝ (fun y=>ρ y ^ 2) p) (planarBasis i)=2*ρ p*((fderiv ℝ ρ p) (planarBasis i)) := ds i
  cases a <;> cases b <;> cases c <;>
    simp [koszul,entry,inverseEntry,connection,rate,radiusUpper,horizontalΓ,baseΓ,blockSymbol,firstBlock,
      Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.fromBlocks,Matrix.of_apply,ds,ds',orbitD_zero,orbitD] <;> first | rfl | field_simp [nh] <;> ring

/-- Trace of the coordinate curvature. All differentiations here apply to
the connection field itself, not to independent curvature parameters. -/
def ricci (Q : OrbitPlane→OrbitMatrix) (ρ : OrbitPlane→ℝ) (p : OrbitPlane) (i j : Slot) : ℝ :=
  ∑ a, (rate a (fun y=>connection Q ρ y a i j) p - rate i (fun y=>connection Q ρ y a a j) p +
    ∑ b,(connection Q ρ p b i j*connection Q ρ p a a b-connection Q ρ p b a j*connection Q ρ p a i b))

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedChart
