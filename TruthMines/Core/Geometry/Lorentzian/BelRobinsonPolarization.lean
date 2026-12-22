module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonFrame
public import TruthMines.Core.Geometry.Lorentzian.PolarizedMaxwellDivergence
/-! # Exact Maxwell polarization of all five Bel–Robinson contractions -/
@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Core.Geometry.Lorentzian.PolarizedMaxwell
variable {ι κ V : Type*} [Fintype ι] [DecidableEq ι]

def gramEntry (e : ι → ℝ) (a b : ι) : ℝ := if a=b then e a else 0
def pairing (e : ι → ℝ) (F G : ι → ι → ℝ) (a b : ι) : ℝ :=
  ∑ i, e i * (F a i * G b i)
def sqPair (e : ι → ℝ) (F G : ι → ι → ℝ) : ℝ :=
  ∑ j, ∑ i, e j * e i * (F i j * G i j)
/-- Polarized Maxwell stress in a signed tangent frame. -/
def stressValue (e : ι → ℝ) (F G : ι → ι → ℝ) (a b : ι) : ℝ :=
  pairing e F G a b + pairing e G F a b - gramEntry e a b / 2 * sqPair e F G

/-- The second-pair contraction subtracts one quarter of its metric trace.
This coefficient supplies both the second negative half-trace and the
positive one-eighth double trace. -/
def weightedSuper (e : ι → ℝ) (T : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ :=
  let U (k l i j : ι) := T i j k l
  (∑ k, e k * stressValue e (U c k) (U d k) a b) -
    gramEntry e c d / 4 * (∑ l, e l * (∑ k, e k * stressValue e (U k l) (U k l) a b))

private theorem weighted_sub [Fintype κ] (E X Y T : κ → ℝ) (s : ℝ) :
    (∑ k, E k*(X k + Y k - s*T k)) = (∑ k,E k*X k) + (∑ k,E k*Y k) - s*(∑ k,E k*T k) := by
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem expand_stress [Fintype κ] (E : κ → ℝ) (e : ι → ℝ) (F G : κ → ι → ι → ℝ) (a b : ι) :
    (∑ k, E k * stressValue e (F k) (G k) a b) =
    (∑ k, E k * pairing e (F k) (G k) a b) + (∑ k, E k * pairing e (G k) (F k) a b) -
      gramEntry e a b/2 * (∑ k, E k*sqPair e (F k) (G k)) :=
  weighted_sub _ _ _ _ _

variable [AddCommGroup V] [Module ℝ V]
/-- Exact polarization of all five original contractions, including the
mixed double-trace coefficients; no symmetry of the tensor is required. -/
theorem signed_polynomial (W : CovariantFour V) (e : ι → ℝ) (F : ι → V) (a b c d : ι) :
    BelRobinson.FrameAlgebra.polynomial W.eval F (fun i => e i • F i) (F a) (F b) (F c) (F d)
      (gramEntry e a b / 2) (gramEntry e c d / 2) (gramEntry e a b * gramEntry e c d / 8) =
    weightedSuper e (fun i j k l => W.eval (F i) (F j) (F k) (F l)) a b c d := by
  let U (c k i j : ι) := W.eval (F i) (F j) (F c) (F k)
  let A (c d : ι) := ∑ k, e k * pairing e (U c k) (U d k) a b
  let S (c d : ι) := ∑ k, e k * sqPair e (U c k) (U d k)
  let B := ∑ l, e l * (∑ k, e k * pairing e (U k l) (U k l) a b)
  let C := ∑ l, e l * (∑ k, e k * sqPair e (U k l) (U k l))
  have mid (c d : ι) : (∑ k, ∑ i, W.eval (F a) (F i) (F c) (F k) *
      W.eval (F b) (e i • F i) (F d) (e k • F k)) = A c d := by
    simp only [A,pairing,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro i _
    have h := TensorEvaluation.eval_smul W (F b) (F i) (F d) (F k) 1 (e i) 1 (e k)
    simp only [one_smul,one_mul,mul_one] at h
    simp only [U,h]
    ring
  have left : (∑ k, ∑ j, ∑ i, W.eval (F i) (F j) (F c) (F k) *
      W.eval (e i • F i) (e j • F j) (F d) (e k • F k)) = S c d := by
    simp only [S,sqPair,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    have h := TensorEvaluation.eval_smul W (F i) (F j) (F d) (F k) (e i) (e j) 1 (e k)
    simp only [one_smul,mul_one] at h
    simp only [U,h]; ring
  have right : (∑ l, ∑ k, ∑ i, W.eval (F a) (F i) (F k) (F l) *
      W.eval (F b) (e i • F i) (e k • F k) (e l • F l)) = B := by
    simp only [B,pairing,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro i _
    have h := TensorEvaluation.eval_smul W (F b) (F i) (F k) (F l) 1 (e i) (e k) (e l)
    simp only [one_smul,one_mul] at h
    simp only [U,h]; ring
  have whole : (∑ l, ∑ k, ∑ j, ∑ i, W.eval (F i) (F j) (F k) (F l) *
      W.eval (e i • F i) (e j • F j) (e k • F k) (e l • F l)) = C := by
    simp only [C,sqPair,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    rw [TensorEvaluation.eval_smul]
    dsimp [U]; ring
  have mix : (∑ k, e k * stressValue e (U c k) (U d k) a b) =
      A c d + A d c - gramEntry e a b / 2 * S c d := expand_stress e e _ _ a b
  have inside (l : ι) := expand_stress e e (fun k => U k l) (fun k => U k l) a b
  have square : (∑ l, e l * (∑ k, e k * stressValue e (U k l) (U k l) a b)) =
      B + B - gramEntry e a b/2*C := by
    simp_rw [inside]
    exact weighted_sub _ _ _ _ _
  simp only [BelRobinson.FrameAlgebra.polynomial]
  rw [mid,mid,left,right,whole]
  change _ = (∑ k, e k*stressValue e (U c k) (U d k) a b) -
    gramEntry e c d/4 * (∑ l, e l * (∑ k, e k*stressValue e (U k l) (U k l) a b))
  rw [mix,square]; ring
end TruthMines.Core.Geometry.Lorentzian.PolarizedMaxwell
