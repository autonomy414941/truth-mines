module
public import TruthMines.Results.MyersPerryRigidity.ReferenceJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ingoing connection numerators. All rows share one denominator. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
namespace Ref

open Entry TruthMines.Core.Geometry.Lorentzian Filter Topology

/-- With q=dv−az dφ−b(1−z)dψ, the Killing block has two rank-one
contributions from the derivatives of the mass term. Collect them
before taking products. This also keeps the trace computation small. -/
def connection (a b m : ℝ) (l : I) : Matrix I I (Entry a b) :=
  let h := H a b m
  let s := area a b
  let w := h*s
  let u : Entry a b := R*R
  let c : Entry a b := 1-Z
  let t : Entry a b := Z*c
  let A := u + K (a^2)
  let B := u + K (b^2)
  let D : Entry a b := K (b^2-a^2)
  let α : Entry a b := K a*Z
  let β : Entry a b := K b*c
  let p := ![A*B, A*B-w*s*u, 0, K a*B, K b*A] l
  let T := ![t*D, t*D, K 2*R*t, -K a*c, K b*Z] l
  let U := ![t*D, 0, 0, -K a*c, K b*Z] l
  let V := ![α*B, α*(B+u*w), K (2*a)*R*t, u+K (b^2)*Z, K (a*b)*Z] l
  let W := ![β*A, β*(A+u*w), K (-2*b)*R*t, K (a*b)*c, u+K (a^2)*c] l
  let L : I → Entry a b := fun i => K (e i l)
  let F := fun X Y => K 4*t*(p*X-K 2*R*t*L 2*Y)
  let g₀₀ := F h (-h*D)
  let g₀₃ := F (-h*α) (-w*K a+h*D*α)
  let g₀₄ := F (-h*β) (w*K b+h*D*β)
  let g₃₃ := F (h*α*α-Z) (A+K (2*a)*w*α-h*D*α*α)
  let g₃₄ := F (h*α*β) (w*(K a*β-K b*α)-h*D*α*β)
  let g₄₄ := F (h*β*β-c) (-B-K (2*b)*w*β-h*D*β*β)
  let g₀₁ := K (-4)*u*t*w*L 1
  let g₀₂ := K 2*R*w*U
  let g₁₂ := K 2*R*T
  let g₁₃ := K 4*t*V
  let g₁₄ := K 4*t*W
  let g₂₂ := -p+K 2*R*(t*D-(c-Z)*s)*L 2
  let g₂₃ := K 2*R*(-w*U*α+s*c*L 3)
  let g₂₄ := K 2*R*(-w*U*β-s*Z*L 4)
  !![g₀₀, g₀₁, g₀₂, g₀₃, g₀₄;
     g₀₁, 0, g₁₂, g₁₃, g₁₄;
     g₀₂, g₁₂, g₂₂, g₂₃, g₂₄;
     g₀₃, g₁₃, g₂₃, g₃₃, g₃₄;
     g₀₄, g₁₄, g₂₄, g₃₄, g₄₄]

def tr (a b : ℝ) (i : I) : Entry a b :=
  ![0, K 4*Z*(1-Z)*(area a b+K 2*R*R), K 4*R*Z*(1-Z)*K (b^2-a^2), 0, 0] i

theorem symm_conn (a b m : ℝ) (l i j : I) :
    connection a b m l i j = connection a b m l j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem symm_metric (a b m : ℝ) (i j : I) :
    gTable a b m i j = gTable a b m j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The connection trace is d times the logarithmic derivative of RΣ. -/
theorem trace_conn (a b m : ℝ) (y : Vec5) (i : I) :
    ∑ l, (connection a b m l l i).f y = (tr a b i).f y := by
  fin_cases i <;>
    simp [connection, Fin.sum_univ_five, tr, e, R, Z, area, H] <;> unfold S sigma <;> ring

def rate {a b : ℝ} (p : Entry a b) (i : I) (y : Vec5) := e 1 i * p.dr y + e 2 i * p.dz y

def lowered (a b m : ℝ) (y : Vec5) (k i j : I) : Prop :=
  2 * (∑ l, (gTable a b m k l).f y * (connection a b m l i j).f y) =
    4*y 1*y 2*(1-y 2)*(rate (gTable a b m j k) i y +
      rate (gTable a b m i k) j y - rate (gTable a b m i j) k y)

end Ref

end TruthMines.Results.MyersPerryRigidity
