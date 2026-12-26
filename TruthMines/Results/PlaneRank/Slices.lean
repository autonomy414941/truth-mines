module

public import TruthMines.Results.PlaneRank.Compression
public import TruthMines.Results.PlaneRank.Residual

/-!
# Large slices and independent products

Given a nonzero slice, take a line where its coefficient is nonzero.
On the points of that line the slice is a nonzero scalar times the
off-diagonal matrix. Its image has dimension at least the plane order.
-/

@[expose] public section

open Matrix Finset Module Configuration Configuration.ProjectivePlane
open scoped Classical

namespace TruthMines.Results.PlaneRank

variable {K P L : Type*} [Field K] [Fintype P] [Fintype L]

private theorem diagonal_family {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (f : Fin n → V) (p : Fin n → V →ₗ[K] K)
    (c : K) (hc : c ≠ 0) (h : ∀ i j, p j (f i) = if i = j then c else 0) :
    n ≤ finrank K V := by
  have hi : LinearIndependent K f := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg j
    have hh := DFunLike.congr_arg (p j) hg
    simp only [map_sum, map_smul, map_zero, smul_eq_mul, h, mul_ite, mul_zero,
      Fintype.sum_ite_eq'] at hh
    exact (mul_eq_zero.mp hh).resolve_right hc
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

private theorem off_diagonal {n : ℕ} (B : (P → K) →ₗ[K] (P → K) →ₗ[K] K)
    (u : Fin (n+1) → P → K) (c : K) (hc : c ≠ 0)
    (h : ∀ i j, B (u i) (u j) = if i = j then 0 else c) :
    n ≤ finrank K B.range := by
  let f (i : Fin n) : B.range := ⟨B (u 0 - u i.succ), _, rfl⟩
  have he (i j : Fin n) : (f i).val (u j.succ) = if i = j then c else 0 := by
    change B (u 0 - u i.succ) (u j.succ) = _
    by_cases hij : i = j <;> simp [h, hij, (Fin.succ_ne_zero j).symm]
  let p (j : Fin n) : B.range →ₗ[K] K :=
    { toFun := fun t => t.val (u j.succ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact diagonal_family f p c hc he

theorem slice_rank [Membership P L] [ProjectivePlane P L] (h : (order P L : K) = 0)
    (w : P → K) (hw : (w ᵥ* outside K P L) ≠ 0) :
    order P L ≤ finrank K (slice (outside K P L) w).range := by
  obtain ⟨H, hH⟩ := Function.ne_iff.mp hw
  have hc : Fintype.card {u : P // u ∈ H} = order P L + 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact pointCount_eq P H
  let e := (Fintype.equivFinOfCardEq hc).symm
  let x := fun i => (e i).val
  have hi : Function.Injective x := fun _ _ he => e.injective (Subtype.ext he)
  refine off_diagonal _ (fun i => Pi.single (x i) 1) _ hH ?_
  intro i j
  rw [slice_single]
  simp_rw [triple_line K h (x i) (x j) _ H (e i).property (e j).property]
  by_cases he : i = j
  · simp [he]
  · simp [show x i ≠ x j from hi.ne he, he, vecMul, dotProduct]

variable {I : Type*}

/-- Rows index pairs of chosen inputs, columns index the lines. -/
def products (E : Matrix P L K) (a b : I → P → K) : Matrix (I × I) L K :=
  .of fun ij l => (a ij.1 ᵥ* E) l * (b ij.2 ᵥ* E) l

theorem products_apply (E : Matrix P L K) (a b : I → P → K) (w : P → K) (i j : I) :
    ((products E a b * Eᵀ) *ᵥ w) (i,j) = slice E w (a i) (b j) := by
  rw [← mulVec_mulVec, mulVec_transpose]
  rfl

theorem grid_inverse [Membership P L] [ProjectivePlane P L] [Infinite K]
    [Fintype I] [DecidableEq I] (h : (order P L : K) = 0)
    (hm : 2 * Fintype.card I < order P L)
    (hr : Fintype.card I ^ 2 ≤ (outside K P L).rank) :
    let E := outside K P L
    ∃ (a b : I → P → K) (Z : Matrix P (I × I) K), products E a b * Eᵀ * Z = 1 := by
  let E := outside K P L
  have hh : Fintype.card I ^ 2 ≤ finrank K Eᵀ.mulVecLin.range := by
    change _ ≤ Eᵀ.rank
    rwa [rank_transpose]
  obtain ⟨a,b,hab⟩ := compress (slice E) Eᵀ.mulVecLin hh (fun w hw =>
    hm.trans_le (slice_rank h w (by rwa [mulVecLin_apply, mulVec_transpose] at hw)))
  let D := (1 : Matrix (I × I) (I × I) K)
  choose z hz using fun ij => hab (fun kl => D kl ij)
  refine ⟨a,b,.of fun p ij => z ij p, ?_⟩
  ext ⟨i,j⟩ kl
  change ((products E a b * Eᵀ) *ᵥ z kl) (i,j) = _
  rw [products_apply]
  exact hz kl i j

end TruthMines.Results.PlaneRank
