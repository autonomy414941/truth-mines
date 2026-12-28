module

public import TruthMines.Results.WeylBlackLens.Kernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The sign of the transverse norm from the absence of closed timelike orbits
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

theorem dyad_pair (u v p q : Vec) :
    p ⬝ᵥ (vecMulVec u v) *ᵥ q = (p ⬝ᵥ u)*(q ⬝ᵥ v) := by
  rw [vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul,
    dotProduct_comm v q,mul_comm]

theorem pair_cont (p q : Vec) : Continuous (fun M : Mat => p ⬝ᵥ M *ᵥ q) :=
  continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

namespace Rod
variable {j : Rod} {w : Weyl} {S : Finset ℝ} {x : ℝ}

theorem dilate_transpose (hc : j.n ⬝ᵥ j.c = 1) (t : ℝ) :
    (dilate j.proj t)ᵀ *ᵥ j.n = t • j.n := by
  rw [dilate,proj,transpose_add,transpose_one,transpose_smul,transpose_vecMulVec,add_mulVec,
    one_mulVec,smul_mulVec,vecMulVec_mulVec,dotProduct_comm,hc,MulOpposite.op_one,one_smul,
    sub_smul,one_smul,add_sub_cancel]

theorem recover_scale (hr : j.Regular w x) :
    Tendsto (fun r => r⁻¹*(r⁻¹*(j.n ⬝ᵥ w.g (r,x) *ᵥ j.n))) (𝓝[>] 0) (𝓝 (j.scale x / 4)) := by
  have ht := ((pair_cont j.n j.n).tendsto _).comp hr.transverse
  rw [add_mulVec,hr.ker,zero_add,smul_mulVec,dotProduct_smul,smul_eq_mul,dyad_pair,hr.dual.1,
    mul_one,mul_one] at ht
  apply ht.congr'
  filter_upwards with r
  rw [Function.comp_apply,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,dilate_transpose hr.dual.1,mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul]

theorem positive_scale (hw : w.Vacuum S) (hr : j.Regular w x)
    (hc : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 ≤ j.n ⬝ᵥ w.g (y,x) *ᵥ j.n) : 0 < j.scale x := by
  have hn : j.scale x ≠ 0 := left_ne_zero_of_mul_eq_one (scale_gap hw hr)
  have hh : 0 ≤ j.scale x / 4 := by
    apply ge_of_tendsto (recover_scale hr)
    filter_upwards [hc,self_mem_nhdsWithin] with y hy hz
    have hp := (inv_pos.mpr (mem_Ioi.mp hz)).le
    exact mul_nonneg hp (mul_nonneg hp hy)
  exact lt_of_le_of_ne (by linarith) hn.symm

end Rod

end

/-! ## The surviving determinant in an integral pair of angular directions -/

namespace Rod

def rows (u n : Vec) : Mat := Matrix.of ![time,u,n]

theorem rows_det (u : ℤ × ℤ) (n : Vec) :
    (rows (rotation u) n).det = (u.1:ℝ)*n 2 - (u.2:ℝ)*n 1 := by
  simp [det_fin_three,rows,rotation,time]

theorem components (u n : Vec) (M : Mat) (a b : Fin 3) :
    (rows u n * M * (rows u n)ᵀ) a b = ![time,u,n] a ⬝ᵥ M *ᵥ ![time,u,n] b := by
  rw [dotProduct_mulVec]
  rfl

theorem pair_symm {M : Mat} (h : Mᵀ = M) (u v : Vec) :
    u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  rw [dotProduct_mulVec,← mulVec_transpose,h,dotProduct_comm]

variable {w : Weyl} {j : Rod} {z : ℝ}

theorem kernel_rows (h : j.Regular w z) (hs : (w.g (0,z))ᵀ = w.g (0,z))
    (u : Vec) :
    let g := w.g (0,z)
    let R := rows u j.n
    R * g * Rᵀ = !![time ⬝ᵥ g *ᵥ time, time ⬝ᵥ g *ᵥ u, 0;
                    time ⬝ᵥ g *ᵥ u, u ⬝ᵥ g *ᵥ u, 0; 0,0,0] := by
  have hz (v : Vec) : j.n ⬝ᵥ w.g (0,z) *ᵥ v = 0 := by
    rw [pair_symm hs,h.ker,dotProduct_zero]
  ext a b
  rw [components]
  fin_cases a <;> fin_cases b <;> simp [hz,h.ker,pair_symm hs u time]

theorem det_fill (a b d : ℝ) (v : Vec) (hv : v 2 = 1) :
    (!![a,b,0;b,d,0;0,0,0] + vecMulVec v v).det = a*d - b^2 := by
  simp [det_fin_three,vecMulVec_apply,hv]
  ring

theorem adapted_gap (h : j.Regular w z) (hs : (w.g (0,z))ᵀ = w.g (0,z))
    {u : ℤ × ℤ} (hu : ((u.1:ℝ)*j.n 2 - (u.2:ℝ)*j.n 1)^2 = 1) :
    let g := w.g (0,z)
    let v := rotation u
    j.gap w z = (time ⬝ᵥ g *ᵥ v)^2 - (time ⬝ᵥ g *ᵥ time) * (v ⬝ᵥ g *ᵥ v) := by
  let R := rows (rotation u) j.n
  have hd : R.det^2 = 1 := by unfold R; rw [rows_det,hu]
  have he (M : Mat) : (R * M * Rᵀ).det = M.det := by
    rw [det_mul,det_mul,det_transpose,mul_right_comm,← sq,hd,one_mul]
  have hc : (R *ᵥ j.c) 2 = 1 := h.dual.1
  dsimp only
  rw [gap,← he,mul_add,add_mul,dyad_congr]
  have hh := kernel_rows h hs (rotation u)
  rw [hh,det_fill _ _ _ _ hc,neg_sub]

end Rod

end

end TruthMines.Results.WeylBlackLens
