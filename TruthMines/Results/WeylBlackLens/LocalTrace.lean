module

public import TruthMines.Results.WeylBlackLens.Scaling
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Recovery of the surviving Gram block and potential dyad by shrinking an arc
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

def dyad (n : Vec) : Vec →L[ℝ] Mat := LinearMap.toContinuousLinearMap
  { toFun := fun u => vecMulVec u n
    map_add' := fun u v => add_vecMulVec u v n
    map_smul' := fun r u => smul_vecMulVec r u n }

theorem dyad_rate {b : ℝ → Vec} {x : ℝ} {db : Vec} (h : HasDerivAt b db x) (n : Vec) :
    HasDerivAt (fun t => vecMulVec (b t) n) (vecMulVec db n) x :=
  (dyad n).hasFDerivAt.comp_hasDerivAt x h

theorem dyad_limit {ι : Type*} {l : Filter ι} {u v : ι → Vec} {a b : Vec}
    (h : Tendsto u l (𝓝 a)) (g : Tendsto v l (𝓝 b)) :
    Tendsto (fun t => vecMulVec (u t) (v t)) l (𝓝 (vecMulVec a b)) :=
  (continuous_fst.matrix_vecMulVec continuous_snd).continuousAt.tendsto.comp (h.prodMk_nhds g)

theorem elem_limit {ι : Type*} {l : Filter ι} {f : ι → Mat} {A : Mat}
    (h : Tendsto f l (𝓝 A)) (i j : Fin 3) :
    Tendsto (fun t => f t i j) l (𝓝 (A i j)) :=
  (continuous_id.matrix_elem i j).continuousAt.tendsto.comp h

theorem dyad_congr (M N : Mat) (a b : Vec) :
    M * vecMulVec a b * Nᵀ = vecMulVec (M *ᵥ a) (N *ᵥ b) := by
  rw [mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

theorem det_dyad (a n : Vec) :
    (-1 + vecMulVec a n : Mat).det = n ⬝ᵥ a - 1 := by
  simp only [det_fin_three,Matrix.add_apply,Matrix.neg_apply,Matrix.one_apply,vecMulVec_apply,
    dotProduct,Fin.sum_univ_succ]
  norm_num
  ring

namespace Rod

variable {j : Rod} {x k : ℝ}

/-- LT (43)–(45) and (98) in the fixed frame. -/
def X (j : Rod) (x k : ℝ) := -1 + vecMulVec (j.b x + (k-x) • j.c) j.n

def back (j : Rod) (x k : ℝ) := -1 + vecMulVec (j.c + (k-x)⁻¹ • j.b x) j.n

theorem det_X (h : j.frame x) (k : ℝ) : (j.X x k).det = k-x := by
  simp only [X,det_dyad,dotProduct_add,dotProduct_smul,h.1,h.2,smul_eq_mul]
  ring

theorem projected (h : j.n ⬝ᵥ j.c = 1) : j.proj * j.proj = j.proj := by
  simp [proj,vecMulVec_mul_vecMulVec,h]

theorem invert (h : j.frame x) (hk : k ≠ x) : j.back x k * j.X x k = 1 := by
  have he : j.n ⬝ᵥ (j.b x + (k-x) • j.c) = 1+(k-x) := by
    simp [dotProduct_add,dotProduct_smul,h.1,h.2]
  have hn : k-x ≠ 0 := sub_ne_zero.mpr hk
  unfold back X
  rw [add_mul,mul_add,mul_add,vecMulVec_mul_vecMulVec,he]
  simp only [mul_neg,neg_mul,one_mul,mul_one,vecMulVec_smul,add_vecMulVec,
    smul_vecMulVec]
  match_scalars <;> field_simp <;> ring

theorem invert' (h : j.frame x) (hk : k ≠ x) : j.X x k * j.back x k = 1 :=
  mul_eq_one_comm.mp (invert h hk)

theorem det_back (h : j.frame x) (hk : k ≠ x) : (j.back x k).det = (k-x)⁻¹ := by
  have hd := congrArg Matrix.det (invert h hk)
  rw [det_mul,det_X h,det_one] at hd
  exact eq_inv_of_mul_eq_one_left hd

theorem X_limit {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (hx : Tendsto f l (𝓝 x)) (hk : Tendsto g l (𝓝 k))
    (hb : Tendsto (fun i => j.b (f i)) l (𝓝 (j.b x))) :
    Tendsto (fun i => j.X (f i) (g i)) l (𝓝 (j.X x k)) :=
  tendsto_const_nhds.add (dyad_limit (hb.add ((hk.sub hx).smul_const j.c)) tendsto_const_nhds)

theorem back_limit (j : Rod) (h : k ≠ x) : ContinuousAt (j.back x) k :=
  tendsto_const_nhds.add (dyad_limit (tendsto_const_nhds.add
    (((tendsto_id.sub_const x).inv₀ (sub_ne_zero.mpr h)).smul_const (j.b x))) tendsto_const_nhds)

end Rod

end

/-! ## Transport along an open rod and the shrinking semicircle -/

namespace Rod

variable {j : Rod} {w : Weyl} {k σ r : ℝ}

theorem exterior_rate (hr : 0 < r) (h : j.Regular w (k+σ*r)) (C : Mat) :
    HasDerivAt (fun r => j.X (k+σ*r) k * C)
      (w.b k σ r 1 * (j.X (k+σ*r) k * C)) r := by
  have hx : HasDerivAt (fun s => k+σ*s) σ r := by
    simpa using ((hasDerivAt_id' r).const_mul σ).const_add k
  have hb := h.potential.scomp r hx
  have hd := (dyad_rate (hb.add ((hx.const_sub k).smul_const j.c)) j.n).const_add (-1:Mat)
  have he : w.b k σ r 1 * j.X (k+σ*r) k =
      vecMulVec (σ • j.db (k+σ*r) + (-σ) • j.c) j.n := by
    have hh : j.n ⬝ᵥ (j.b (k+σ*r) + (k-(k+σ*r)) • j.c) = 1 + (k-(k+σ*r)) := by
      simp [dotProduct_add,dotProduct_smul,h.dual.2,h.dual.1]
    simp only [Weyl.b,Weyl.radial,axisPoint,halfTan,sub_self,show (0:ℝ)^2 = 0 by norm_num,
      mul_zero,zero_smul,sub_zero,h.twist,X,mul_add,mul_neg,mul_one,smul_mul_assoc,
      vecMulVec_mul_vecMulVec,hh,vecMulVec_smul]
    simp only [sub_vecMulVec,add_vecMulVec,smul_vecMulVec]
    match_scalars <;> field_simp <;> ring
  rw [← mul_assoc,he]
  exact hd.mul_const C

theorem inner_target (h : j.Regular w k) (d : End) :
    w.target k d.sign (𝓝[>] 0) j.proj j.proj := by
  apply Weyl.target_of_leading (h.currents d)
  intro t
  rw [smul_zero,add_zero,smul_smul,mul_comm]

theorem scale_gram (h : j.Regular w k) (hs : (w.g (0,k))ᵀ = w.g (0,k)) :
    (1+j.proj) * (w.g (0,k) + (j.scale k/4) • vecMulVec j.c j.c) * (1+j.proj)ᵀ =
      w.g (0,k) + j.scale k • vecMulVec j.c j.c := by
  have hg : j.proj * w.g (0,k) = 0 := by
    rw [proj,vecMulVec_mul,← mulVec_transpose,hs,h.ker,vecMulVec_zero]
  have hg' : w.g (0,k) * j.projᵀ = 0 := by
    simpa only [transpose_mul,hs,transpose_zero] using congrArg Matrix.transpose hg
  have hp : (1+j.proj) *ᵥ j.c = j.c + j.c := by
    rw [proj,add_mulVec,one_mulVec,vecMulVec_mulVec,h.dual.1,MulOpposite.op_one,one_smul]
  rw [mul_add,add_mul _ _ (1+j.proj)ᵀ,mul_smul_comm,smul_mul_assoc,dyad_congr,hp]
  simp only [add_mul,hg,one_mul,add_zero,transpose_add,transpose_one,mul_add,hg',
    mul_one,add_vecMulVec,vecMulVec_add]
  module

/-- At the point k the radial Gram matrix limits determine the entire
terminal value, with no unknown normalization. -/
theorem terminal (h : j.Regular w k) (hs : (w.g (0,k))ᵀ = w.g (0,k))
    {u : ℝ → ℝ → Mat} (hu : ∀ᶠ r in 𝓝[>] 0, Flow.Along (w.A k r) 0 1 (u r))
    (hi : ∀ r > 0, u r 0 = w.g (r,k)) :
    Tendsto (fun r => dilate j.proj r⁻¹ * u r 1 * (dilate j.proj r⁻¹)ᵀ)
      (𝓝[>] 0) (𝓝 (w.g (0,k) + j.scale k • vecMulVec j.c j.c)) := by
  have hp := projected (j := j) h.dual.1
  rw [← scale_gram h hs]
  exact Weyl.terminal hu hi self_mem_nhdsWithin hp hp hp hp
    (inner_target h .left) (inner_target h .right) h.transverse

end Rod

/-! ## Normalization at an arbitrary regular point of an open rod -/

/-- The fixed signature pairing at the flat end. -/
def J : Mat := !![-1,0,0;0,1,0;0,0,-1]

theorem cancel_pair {L R X Y : Mat} (hl : IsUnit L) (hr : IsUnit R)
    (h : L * X * Rᵀ = L * Y * Rᵀ) : X = Y :=
  hl.mul_left_cancel (((isUnit_transpose R).mpr hr).mul_right_cancel h)

namespace Rod
variable {j : Rod} {k r σ : ℝ} {w : Weyl}

/-- A boundary frame after removing the vanishing or growing last coordinate. -/
def limitX (n c b : Vec) (σ : ℝ) : Mat := -1 + vecMulVec (b - σ • c) n

theorem exact_scaling (hr : 0 < r) (h : j.frame (k+σ*r)) :
    dilate j.proj r⁻¹ * j.X (k+σ*r) k = limitX j.n j.c (j.b (k+σ*r)) σ := by
  have he : j.n ⬝ᵥ (j.b (k+σ*r) + (k-(k+σ*r)) • j.c) = 1+(k-(k+σ*r)) := by
    simp [dotProduct_add,dotProduct_smul,h.1,h.2]
  simp only [dilate,proj,X,add_mul,mul_add,one_mul,mul_neg,mul_one,
    smul_mul_assoc,vecMulVec_mul_vecMulVec,he,vecMulVec_smul]
  simp only [limitX,sub_vecMulVec,add_vecMulVec,smul_vecMulVec]
  match_scalars <;> field_simp; ring

theorem scaled_limit {l : Filter ℝ} {b₀ : Vec} (hr : ∀ᶠ r in l, 0 < r)
    (h : ∀ᶠ r in l, j.frame (k+σ*r)) (hb : Tendsto (fun r => j.b (k+σ*r)) l (𝓝 b₀)) :
    Tendsto (fun r => dilate j.proj r⁻¹ * j.X (k+σ*r) k) l (𝓝 (limitX j.n j.c b₀ σ)) := by
  have hl : Tendsto (fun r => limitX j.n j.c (j.b (k+σ*r)) σ) l
      (𝓝 (limitX j.n j.c b₀ σ)) :=
    tendsto_const_nhds.add (dyad_limit (hb.sub_const _) tendsto_const_nhds)
  exact hl.congr' ((hr.and h).mono fun _ hh => (exact_scaling hh.1 hh.2).symm)

theorem scaled_unit (h : j.frame k) (hσ : σ ≠ 0) :
    IsUnit (limitX j.n j.c (j.b k) σ) := by
  rw [isUnit_iff_isUnit_det,limitX,det_dyad,dotProduct_sub,dotProduct_smul,h.1,h.2,
    smul_eq_mul,mul_one,sub_right_comm,sub_self,zero_sub]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hσ)

/-- The matrix computed directly on a rod from the surviving Gram block
and the Ernst potentials. -/
def value (j : Rod) (w : Weyl) (k : ℝ) : Mat :=
  -w.g (0,k) + j.scale k • vecMulVec (j.b k) (j.b k)

theorem sign_test (h : j.Regular w k) (hs : (w.g (0,k))ᵀ = w.g (0,k)) :
    limitX j.n j.c (j.b k) (-1) * (-j.value w k) * (limitX j.n j.c (j.b k) 1)ᵀ =
      w.g (0,k) + j.scale k • vecMulVec j.c j.c := by
  have hg (σ) : limitX j.n j.c (j.b k) σ * w.g (0,k) = -w.g (0,k) := by
    rw [limitX,add_mul,neg_mul,one_mul,vecMulVec_mul,← mulVec_transpose,hs,h.ker,
      vecMulVec_zero,add_zero]
  have hg' : w.g (0,k) * (limitX j.n j.c (j.b k) 1)ᵀ = -w.g (0,k) := by
    simpa only [transpose_mul,hs,transpose_neg] using congrArg Matrix.transpose (hg 1)
  have hb (σ) : limitX j.n j.c (j.b k) σ *ᵥ j.b k = (-σ) • j.c := by
    rw [limitX,add_mulVec,neg_mulVec,one_mulVec,vecMulVec_mulVec,h.dual.2,
      MulOpposite.op_one,one_smul]
    module
  rw [value,neg_add,neg_neg,mul_add,add_mul,hg,neg_mul,hg',neg_neg,mul_neg,neg_mul,
    mul_smul_comm,smul_mul_assoc,dyad_congr,hb,hb]
  simp

theorem recovery (h : j.Regular w k) (hs : (w.g (0,k))ᵀ = w.g (0,k))
    {C : Mat}
    (h₁ : ∀ᶠ r in 𝓝[>] 0, j.frame (k + -1*r) ∧ j.frame (k + 1*r))
    (hc : Tendsto (fun r => dilate j.proj r⁻¹ *
      (j.X (k + -1*r) k * C * (j.X (k + 1*r) k)ᵀ) * (dilate j.proj r⁻¹)ᵀ)
      (𝓝[>] 0) (𝓝 (w.g (0,k) + j.scale k • vecMulVec j.c j.c))) :
    C = -j.value w k := by
  have ht (σ : ℝ) : Tendsto (fun r => j.b (k+σ*r)) (𝓝[>] 0) (𝓝 (j.b k)) := by
    apply h.potential.continuousAt.tendsto.comp
    simpa using! (((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul σ).const_add k).mono_left
      (show 𝓝[>] 0 ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  have hl := scaled_limit (l := 𝓝[>] 0) self_mem_nhdsWithin (h₁.mono fun _ hr => hr.1) (ht (-1))
  have hr := scaled_limit (l := 𝓝[>] 0) self_mem_nhdsWithin (h₁.mono fun _ hr => hr.2) (ht 1)
  refine cancel_pair (scaled_unit h.dual (by norm_num : (-1:ℝ) ≠ 0))
    (scaled_unit h.dual one_ne_zero) ?_
  rw [sign_test h hs]
  apply tendsto_nhds_unique ((hl.mul_const C).mul (tr_limit hr))
  simpa only [transpose_mul,mul_assoc,Pi.mul_def] using! hc

end Rod

end

end TruthMines.Results.WeylBlackLens
