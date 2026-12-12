import TruthMines.FanSubfieldObstruction.NrcSecantChart
import TruthMines.FanSubfieldObstruction.GlynnMonomialActions

/-!
# All conjugate secants of the normal rational quartic over the nine-element field

Every monic irreducible quadratic is $(x-v)^2-u^2\delta$ for some base-field
$v$ and nonzero $u$. The affine substitution $x=uz+v$ relabels the finite
points of the quartic and fixes infinity. Its symmetric fourth power changes
the five projected coordinates. The height $(x+t)/(x^2+lx+c)$ then becomes
$u^{-1}(z+(t+v)/u)/(z^2-\delta)$. This transports the full Chowdhury kernel.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

variable {K : Type*} [Field K]

/-- The constant and linear parts of the height from a quadratic denominator. -/
def quadraticDirection (l c : F9) (b : Bool) (i : Fin 10) : F9 :=
  if h : i.val < 9 then
    let x := node ⟨i.val,h⟩
    (if b then 1 else x) / (x^2 + l*x + c)
  else 0

def quadraticHeight (φ : F9 →+* K) (l c : F9) (t : K) (i : Fin 10) : K :=
  φ (quadraticDirection l c false i) + t * φ (quadraticDirection l c true i)

/-- Lift with finite height $(x+t)/(x^2+lx+c)$ and height zero at infinity. -/
def quadraticLift (φ : F9 →+* K) (l c : F9) (t : K) : Fin 11 → Fin 6 → K :=
  Fin.cons (Pi.single 0 1) (fun i =>
    Fin.cons (quadraticHeight φ l c t i) (fun j => φ (base i j)))

private def sample (l c : F9) (b : Bool) : Fin 11 → Fin 6 → F9 :=
  Fin.cons (if b then 0 else Pi.single 0 1) (fun i =>
    Fin.cons (quadraticDirection l c b i) (fun j => if b then 0 else base i j))

private theorem expansion (φ : F9 →+* K) (l c : F9) (t : K) (i : Fin 11) (j : Fin 6) :
    quadraticLift φ l c t i j = φ (sample l c false i j) + t * φ (sample l c true i j) := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [quadraticLift,quadraticHeight,sample]

private theorem model (φ : F9 →+* K) (t : K) : quadraticLift φ 0 (-delta) t = lift φ t := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [quadraticLift,quadraticHeight,lift,height,quadraticDirection,direction,sub_eq_add_neg]

private def labelDigit (x : F9) := x.re.val + 3 * x.im.val

private theorem digit_right : ∀ x, fin9ToF9 (Fin.ofNat 9 (labelDigit x)) = x := by decide +kernel

private theorem of_digits {P : F9 → Prop} (h : ∀ i, P (fin9ToF9 i)) (x : F9) : P x :=
  digit_right x ▸ h (Fin.ofNat 9 (labelDigit x))

local macro "check_affine" : tactic =>
  `(tactic| (apply of_digits; intro i; fin_cases i <;> apply of_digits <;> intro j <;>
    fin_cases j <;> decide +kernel))

private def labelAt (v u : F9) (i : Fin 11) : Fin 11 :=
  if i = 0 ∨ i = 10 then i else
    let x := node (Fin.ofNat 9 (i.val-1))
    Fin.ofNat 11 (1 + labelDigit ((x-v)/u))

private def scaleAt (u : F9) (i : Fin 11) : F9 :=
  if i = 0 then u else if i = 10 then (u^4)⁻¹ else 1

private def affineChange (v u : F9) : Matrix (Fin 6) (Fin 6) F9 :=
  Matrix.of (Fin.cons (Pi.single 0 u⁻¹) (fun j => Fin.cons 0 (fun k =>
    (j.val.choose k.val : F9) * u^k.val * v^(j.val-k.val))))

private theorem label_undo : ∀ v u : F9, u ≠ 0 → ∀ i,
    labelAt (-v/u) u⁻¹ (labelAt v u i) = i ∧ labelAt v u (labelAt (-v/u) u⁻¹ i) = i := by
  decide +kernel

private def perm (v u : F9) (hu : u ≠ 0) : Equiv.Perm (Fin 11) where
  toFun := labelAt v u
  invFun := labelAt (-v/u) u⁻¹
  left_inv i := (label_undo v u hu i).1
  right_inv i := (label_undo v u hu i).2

private theorem change_undo : ∀ v u : F9, u ≠ 0 →
    affineChange (-v/u) u⁻¹ * affineChange v u = 1 := by check_affine

private theorem scales : ∀ u : F9, u ≠ 0 → ∀ i, scaleAt u i ≠ 0 := by decide +kernel

private def pushSample (v u : F9) (b : Bool) (i : Fin 11) (j : Fin 6) : F9 :=
  scaleAt u i * (affineChange v u).mulVec (sample 0 (-delta) b (labelAt v u i)) j

private theorem samples : ∀ v u : F9, u ≠ 0 → ∀ i j,
    sample (-2*v) (v^2-u^2*delta) false i j =
      pushSample v u false i j + v/u * pushSample v u true i j ∧
    sample (-2*v) (v^2-u^2*delta) true i j = (pushSample v u true i j)/u := by
  check_affine

/-- Every monic quadratic over the base field without a rational root lies in the
affine orbit of the chosen nonsplit quadratic. -/
theorem quadratic_normal_form : ∀ l c : F9, (∀ x : F9, x^2 + l*x + c ≠ 0) →
    ∃ v u : F9, u ≠ 0 ∧ l = -2*v ∧ c = v^2-u^2*delta := by decide +kernel

/-- The rational change of parameter transports the full parent kernel over every
extension field, simultaneously for every conjugate pair of poles. -/
theorem quadratic_transport (φ : F9 →+* K) (v u : F9) (hu : u ≠ 0) (t : K) :
    (IsArc (quadraticLift φ (-2*v) (v^2-u^2*delta) t) ↔ IsArc (lift φ ((t+φ v)/φ u))) ∧
    (LiesOnNRC (quadraticLift φ (-2*v) (v^2-u^2*delta) t) ↔ LiesOnNRC (lift φ ((t+φ v)/φ u))) ∧
    (DegreeTwoDeficientArc (quadraticLift φ (-2*v) (v^2-u^2*delta) t) ↔
      DegreeTwoDeficientArc (lift φ ((t+φ v)/φ u))) := by
  let P := (affineChange v u).map φ
  let S := fun i => φ (scaleAt u i)
  have hP : P.det ≠ 0 := (RingHom.map_det φ (affineChange v u)) ▸
    (map_ne_zero φ).mpr (Matrix.det_ne_zero_of_left_inverse (change_undo v u hu))
  have hs (i) : S i ≠ 0 := (map_ne_zero φ).mpr (scales u hu i)
  let z := (t+φ v)/φ u
  have config : quadraticLift φ (-2*v) (v^2-u^2*delta) t =
      fun i => S i • P.mulVec (lift φ z (perm v u hu i)) := by
    funext i j
    rw [expansion, (samples v u hu i j).1, (samples v u hu i j).2, ← model]
    simp only [map_add, map_mul, map_div₀]
    change _ = φ (scaleAt u i) * ∑ k, φ (affineChange v u j k) *
      quadraticLift φ 0 (-delta) z (labelAt v u i) k
    simp only [expansion, mul_add, sum_add_distrib]
    have sep (b : Bool) : φ (pushSample v u b i j) =
        φ (scaleAt u i) * ∑ k, φ (affineChange v u j k) *
          φ (sample 0 (-delta) b (labelAt v u i) k) := by
      simp [pushSample,Matrix.mulVec,dotProduct]
    rw [sep,sep]
    simp only [mul_left_comm (φ (affineChange v u j _)) z, ← mul_sum]
    dsimp [z]
    ring
  rw [config]
  refine ⟨?_, ?_, degreeTwoDeficientArc_monomial_iff _ (perm v u hu) P S hP hs⟩
  · rw [isArc_transform_iff hP hs]
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using isArc_comp_equiv h (perm v u hu).symm
    · exact fun h => isArc_comp_equiv h (perm v u hu)
  · rw [liesOnNRC_transform_iff hP hs]
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using liesOnNRC_comp_equiv h (perm v u hu).symm
    · exact fun h => liesOnNRC_comp_equiv h (perm v u hu)

end TruthMines.FanSubfieldObstruction.NrcSecant
