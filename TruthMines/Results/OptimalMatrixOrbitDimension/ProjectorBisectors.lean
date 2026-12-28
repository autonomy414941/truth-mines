module

public import TruthMines.Results.OptimalMatrixOrbitDimension.ProjectorShell

/-! # Exact rank-one identities at opposite bisectors -/

@[expose] public section

open Real WithLp
open scoped InnerProductSpace ComplexConjugate

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The signed mixed terms in a Hermitian rank-one Gram matrix. -/
noncomputable def rowCross (x y : RowSpace 𝕜 n) : SquareSpace 𝕜 n :=
  toLp 2 fun ij => conj (x ij.1)*y ij.2+conj (y ij.1)*x ij.2

theorem rowProjector_real_span (x y : RowSpace 𝕜 n) (a b : ℝ) :
    rowProjector ((a:𝕜) • x+(b:𝕜) • y) =
      a^2 • rowProjector x + b^2 • rowProjector y + (a*b) • rowCross x y := by
  ext ij
  simp only [rowProjector,rowCross,PiLp.toLp_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,RCLike.real_smul_eq_coe_mul,map_add,map_mul,
    RCLike.conj_ofReal,RCLike.ofReal_pow]; ring

noncomputable def bisector (x y : RowSpace 𝕜 n) : RowSpace 𝕜 n :=
  ((((sqrt 2)⁻¹:ℝ):𝕜) • x) + ((((sqrt 2)⁻¹:ℝ):𝕜) • y)

theorem twice_half_sq : 2*((((sqrt 2)⁻¹:ℝ):𝕜))^2 = 1 := by
  have hh : 2*((sqrt 2)⁻¹)^2 = 1 := by rw [inv_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have h := congrArg (RCLike.ofReal (K := 𝕜)) hh
  simpa only [RCLike.ofReal_mul,RCLike.ofReal_pow,RCLike.ofReal_ofNat,RCLike.ofReal_one] using h

theorem bisector_cross (x y : RowSpace 𝕜 n) :
    rowCross (bisector x y) (bisector x (-y)) = rowProjector x-rowProjector y := by
  ext ij
  let b : 𝕜 := (((sqrt 2)⁻¹:ℝ):𝕜)
  have hb : 2*b^2 = 1 := twice_half_sq
  simp only [rowCross,bisector,rowProjector,PiLp.toLp_apply,PiLp.smul_apply,
    PiLp.add_apply,PiLp.neg_apply,PiLp.sub_apply,smul_eq_mul,map_add,map_mul,
    map_neg,RCLike.conj_ofReal]
  change _ = conj (x ij.1)*x ij.2-conj (y ij.1)*y ij.2
  change (b*conj (x ij.1)+b*conj (y ij.1))*(b*x ij.2+b*(-y ij.2))+
    (b*conj (x ij.1)+b*(-conj (y ij.1)))*(b*x ij.2+b*y ij.2) = _
  linear_combination (conj (x ij.1)*x ij.2-conj (y ij.1)*y ij.2)*hb

theorem bisector_projectors_sum (x y : RowSpace 𝕜 n) :
    rowProjector (bisector x y)+rowProjector (bisector x (-y)) = rowProjector x+rowProjector y := by
  ext ij
  let b : 𝕜 := (((sqrt 2)⁻¹:ℝ):𝕜)
  have hb : 2*b^2 = 1 := twice_half_sq
  simp only [rowProjector,bisector,PiLp.smul_apply,PiLp.add_apply,
    PiLp.neg_apply,smul_eq_mul,map_add,map_mul,map_neg,RCLike.conj_ofReal]
  change (b*conj (x ij.1)+b*conj (y ij.1))*(b*x ij.2+b*y ij.2)+
    (b*conj (x ij.1)+b*(-conj (y ij.1)))*(b*x ij.2+b*(-y ij.2)) = _
  linear_combination (conj (x ij.1)*x ij.2+conj (y ij.1)*y ij.2)*hb

theorem rotating_bisector_relation (x y : RowSpace 𝕜 n) (d : ℝ) :
    let v := bisector x y
    let w := bisector x (-y)
    rowProjector (circleRow v w d)-rowProjector v =
      (sin d*cos d) • (rowProjector x-rowProjector y) +
      sin d^2 • (rowProjector w-rowProjector v) := by
  dsimp only
  unfold circleRow
  rw [rowProjector_real_span,bisector_cross]
  rw [show cos d^2=1-sin d^2 by linarith [sin_sq_add_cos_sq d]]
  simp only [sub_smul,smul_sub,one_smul,mul_comm (cos d) (sin d)]
  abel

end TruthMines.Results.OptimalMatrixOrbitDimension
