module
public import TruthMines.Results.MyersPerryRigidity.ComparisonExterior
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The null screen contraction in the stationary Cartesian frame.
Subtract the two null slots from the Hessian and reflect the inverse
metric along a timelike direction annihilated by the remainder. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open scoped Kronecker
namespace Optics

abbrev Mat := Matrix I I ℝ

variable {G R B H : Mat} {n L V : E}

theorem dualSymm (hg : G.IsSymm) (X : E) : X ᵥ* G = G *ᵥ X := by
  simpa only [hg.eq] using vecMul_transpose G X

theorem outer (u v w : E) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp [mulVec,dotProduct,vecMulVec,Finset.mul_sum,mul_comm,mul_left_comm]

theorem selfAdj (hg : G.IsSymm) (x y : E) :
    x ⬝ᵥ (G *ᵥ y) = (G *ᵥ x) ⬝ᵥ y := by rw [dotProduct_mulVec,dualSymm hg]

private theorem trace_tensor (hr : R.IsSymm) (hb : B.IsSymm) :
    (R * B * R * B).trace =
      (fun p : I × I => B p.1 p.2) ⬝ᵥ
        ((R ⊗ₖ R) *ᵥ (fun p : I × I => B p.1 p.2)) := by
  simp only [trace,diag_apply,mul_apply,dotProduct,mulVec,Fintype.sum_prod_type,
    kronecker_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show B j i = B i j from congrFun (congrFun hb i) j,
    show R l j = R j l from congrFun (congrFun hr j) l]
  ring

theorem trace_strict (hr : R.PosDef) (hb : B.IsSymm) (hne : B ≠ 0) :
    0 < ((R * B) * (R * B)).trace := by
  have hs : R.IsSymm := by
    have h := hr.isHermitian
    rwa [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial] at h
  rw [← Matrix.mul_assoc,trace_tensor hs hb]
  have hx : (fun p : I × I => B p.1 p.2) ≠ 0 := by
    intro h
    exact hne (by ext i j; exact congrFun h (i,j))
  simpa using (hr.kronecker hr).dotProduct_mulVec_pos hx

/-- The metric with the sign of a unit timelike direction flipped is positive. -/
private theorem reflected_pos (hg : G.IsSymm)
    (hs : ∀ X : E, X 0 = 0 → X ≠ 0 → 0 < form G X X)
    (hv : form G V V = -1) (Y : E) (hy : Y ≠ 0) :
    0 < form G Y Y + 2*(form G Y V)^2 := by
  have hv₀ : V 0 ≠ 0 := by
    intro h
    have he : V ≠ 0 := by rintro rfl; simp [form] at hv
    linarith only [hs _ h he,hv]
  by_cases hz : Y 0 = 0
  · exact add_pos_of_pos_of_nonneg (hs Y hz hy) (by positivity)
  let t := Y 0 / V 0
  have ht : t ≠ 0 := div_ne_zero hz hv₀
  have h₀ : (Y - t • V) 0 = 0 := by simp [t,div_mul_cancel₀ _ hv₀]
  have hn : 0 ≤ form G (Y - t • V) (Y - t • V) := by
    by_cases h : Y - t • V = 0
    · rw [h]; simp [form]
    exact (hs _ h₀ h).le
  rw [Ref.form_sub _ hg,hv] at hn
  nlinarith only [hn,sq_nonneg (form G Y V+t/2),sq_pos_of_ne_zero ht]

theorem reflection (hg : G.IsSymm) (hd : G.det ≠ 0)
    (hs : ∀ X : E, X 0 = 0 → X ≠ 0 → 0 < form G X X)
    (hv : form G V V = -1) : (G⁻¹ + (2:ℝ) • vecMulVec V V).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_add,
      transpose_smul,transpose_vecMulVec,hg.inv.eq]
  intro p hp
  let Y := G⁻¹ *ᵥ p
  have he : G *ᵥ Y = p := by
    unfold Y
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  have hy : Y ≠ 0 := by intro h; rw [h,mulVec_zero] at he; exact hp he.symm
  have hu := reflected_pos hg hs hv Y hy
  rw [Ref.form_dot, Ref.form_dot,selfAdj hg Y V,he,dotProduct_comm Y p] at hu
  simp only [star_trivial,add_mulVec,smul_mulVec,outer,dotProduct_add,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm V p]
  unfold Y at hu
  linarith only [hu]

private theorem screen_positive (hg : G.IsSymm) (hd : G.det ≠ 0)
    (hs : ∀ X : E, X 0 = 0 → X ≠ 0 → 0 < form G X X)
    (hl : G⁻¹ *ᵥ n = L) (hh : n ⬝ᵥ L = 0) (hu : n ⬝ᵥ n = 1)
    (hb : B.IsSymm) (h₀ : B *ᵥ n = 0) (h₁ : B *ᵥ L = 0)
    (hne : B ≠ 0) : 0 < ((G⁻¹ * B)*(G⁻¹ * B)).trace := by
  let V := n - ((form G n n+1)/2) • L
  have he : G *ᵥ L = n := by
    rw [← hl, mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  have hv : form G V V = -1 := by
    unfold V
    rw [Ref.form_sub _ hg,Ref.form_dot G n L,Ref.form_dot G L L,he,hu,dotProduct_comm L n,hh]
    ring
  have hB : V ᵥ* B = 0 := by
    rw [dualSymm hb]
    unfold V
    rw [mulVec_sub,mulVec_smul,h₀,h₁,smul_zero,sub_zero]
  have h := trace_strict (reflection hg hd hs hv) hb hne
  rw [add_mul,smul_mul_assoc,vecMulVec_mul,hB,vecMulVec_zero,smul_zero,add_zero] at h
  exact h

private theorem trace_correction {k : E} {κ : ℝ}
    (hg : G.IsSymm) (hl : G⁻¹ *ᵥ n = L) (hh : n ⬝ᵥ L = 0)
    (hb : B.IsSymm) (h₁ : B *ᵥ L = 0) (hk : k ⬝ᵥ L = κ)
    (he : H = B + vecMulVec n k + vecMulVec k n) :
    ((G⁻¹ * H)*(G⁻¹ * H)).trace = ((G⁻¹ * B)*(G⁻¹ * B)).trace + 2*κ^2 := by
  have hkn : n ⬝ᵥ (G⁻¹ *ᵥ k) = κ := by rw [selfAdj hg.inv,hl,dotProduct_comm,hk]
  let M := G⁻¹ * B
  have hm : M *ᵥ L = 0 := by unfold M; rw [← mulVec_mulVec,h₁,mulVec_zero]
  have hn : n ᵥ* M = 0 := by
    unfold M
    rw [← vecMul_vecMul,dualSymm hg.inv,hl,dualSymm hb,h₁]
  have hc : G⁻¹ * H = M + vecMulVec L k + vecMulVec (G⁻¹ *ᵥ k) n := by
    rw [he,mul_add,mul_add,mul_vecMulVec,mul_vecMulVec,hl]
  have tr (x y : E) : (M * vecMulVec x y).trace = y ⬝ᵥ M *ᵥ x := by
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  have ht (x : E) : (M * vecMulVec x n).trace = 0 := by
    rw [tr,dotProduct_mulVec,hn,zero_dotProduct]
  have hl' : (M * vecMulVec L k).trace = 0 := by rw [tr,hm,dotProduct_zero]
  rw [hc]
  simp only [mul_add,add_mul,trace_add,ht,hl',
    trace_mul_comm (vecMulVec _ _) M,vecMulVec_mul_vecMulVec,trace_vecMulVec,
    dotProduct_smul,smul_eq_mul,hh,hk,hkn,dotProduct_comm L k,dotProduct_comm L n,
    dotProduct_comm (G⁻¹ *ᵥ k) n]
  ring

/-- Nonnegative screen square, with its exact rigidity case. The
Cartesian radial covector n also represents the transverse radial ray.
Its normalization is Euclidean. No null frame needs to be chosen. -/
theorem screen_bound {κ : ℝ} (hg : G.IsSymm) (hd : G.det ≠ 0)
    (hs : ∀ X : E, X 0 = 0 → X ≠ 0 → 0 < form G X X)
    (hl : G⁻¹ *ᵥ n = L) (hh : n ⬝ᵥ L = 0) (hu : n ⬝ᵥ n = 1)
    (hH : H.IsSymm) (he : H *ᵥ L = κ • n) :
    2*κ^2 ≤ ((G⁻¹ * H)*(G⁻¹ * H)).trace ∧
    (((G⁻¹ * H)*(G⁻¹ * H)).trace = 2*κ^2 → ∀ X : E, n ⬝ᵥ X = 0 → form H X X = 0) := by
  let k := H *ᵥ n - ((n ⬝ᵥ H *ᵥ n)/2) • n
  let B := H - vecMulVec n k - vecMulVec k n
  have hsym : B.IsSymm := by
    unfold B IsSymm
    rw [transpose_sub,transpose_sub,hH.eq,transpose_vecMulVec,transpose_vecMulVec,sub_right_comm]
  have hk : k ⬝ᵥ L = κ := by
    unfold k
    rw [sub_dotProduct,smul_dotProduct,← selfAdj hH,he,dotProduct_smul,hu,hh]
    simp
  have h₀ : B *ᵥ n = 0 := by
    have hn : k ⬝ᵥ n = (n ⬝ᵥ H *ᵥ n)/2 := by
      unfold k
      rw [sub_dotProduct,smul_dotProduct,hu,dotProduct_comm (H *ᵥ n) n,smul_eq_mul]
      ring
    unfold B
    rw [sub_mulVec,sub_mulVec,outer,outer,hu,hn,one_smul,sub_self]
  have h₁ : B *ᵥ L = 0 := by
    unfold B
    rw [sub_mulVec,sub_mulVec,outer,outer,hk,he,hh,zero_smul,sub_self,sub_zero]
  have hdec : H = B + vecMulVec n k + vecMulVec k n := by unfold B; abel
  have ht := trace_correction hg hl hh hsym h₁ hk hdec
  by_cases hz : B = 0
  · rw [hz,mul_zero,mul_zero,trace_zero,zero_add] at ht
    refine ⟨ht.ge,fun _ X hX => ?_⟩
    rw [hdec,hz,zero_add,Ref.form_add,Ref.form_pair,Ref.form_pair,hX]
    ring
  · have hp := screen_positive hg hd hs hl hh hu hsym h₀ h₁ hz
    exact ⟨by linarith only [ht,hp],fun e => False.elim (by linarith only [ht,hp,e])⟩

end Optics

end TruthMines.Results.MyersPerryRigidity
