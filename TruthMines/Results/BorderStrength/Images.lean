module

public import TruthMines.Core.Algebra.PolynomialStrength
public import TruthMines.Results.BorderStrength.Testing

/-!
A sufficiently large subspace of the auxiliary variables produces more
than m independent directions in the 2m-dimensional space of paired quadrics.
-/

@[expose] public section

open Finset Module TruthMines.Core.Algebra.PolynomialStrength

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {I J A B K D : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Field K]
  [AddCommGroup D] [Module K D]

def four (w : I → J → K) (a x : I → K) (u y : J → K) :=
  ∑ j, (∑ i, (a i * x i) * w i j) * u j * y j

theorem joint {U E : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup E] [Module K E] (L : U →ₗ[K] D) (M : U →ₗ[K] E) :
    finrank K (L.prod M).range = finrank K L.range +
      finrank K (M.comp L.ker.subtype).range := by
  have he : (M.comp L.ker.subtype).ker = (L.prod M).ker.comap L.ker.subtype := by
    ext x
    simp [LinearMap.mem_ker]
  have hi : (L.prod M).ker ≤ L.ker := by rw [LinearMap.ker_prod]; exact inf_le_left
  have hf := (M.comp L.ker.subtype).finrank_range_add_finrank_ker
  rw [he,(Submodule.comapSubtypeEquivOfLe hi).finrank_eq] at hf
  have hL := L.finrank_range_add_finrank_ker
  have hM := (L.prod M).finrank_range_add_finrank_ker
  omega

theorem large_image {w : I → J → K} (hw : Separates w)
    (L : (I → K) →ₗ[K] (A → K)) (a : I → K)
    (ha : ∀ x : I → K, L x = 0 → (∀ i, a i * x i = 0) → x = 0)
    (R : (J → K) →ₗ[K] D) (G : (I → K) →ₗ[K] Hyper B K)
    (N : (J → K) →ₗ[K] (J → K) →ₗ[K] Hyper B K)
    (hd : Fintype.card I ≤ Fintype.card J)
    (h : ∀ x, L x = 0 → ∀ u, R u = 0 → ∀ y, R y = 0 →
      pair B K (G x) (N u y) = four w a x u y) :
    ∃ u, R u = 0 ∧ min (Fintype.card I) (Fintype.card J - 2 * finrank K R.range) ≤
      Fintype.card A + finrank K (LinearMap.range ((N u).comp R.ker.subtype)) := by
  classical
  obtain ⟨u,s,hu,hs,ht⟩ := tests R.rangeRestrict
  obtain ⟨d,hc,hsize⟩ := supplement s _ hd
  have hz (v) : R.rangeRestrict v = 0 ↔ R v = 0 := Subtype.ext_iff
  simp only [hz] at hu ht
  refine ⟨u,hu,?_⟩
  let W := LinearMap.range ((N u).comp R.ker.subtype)
  let F : (I → K) →ₗ[K] Dual K W := (pair B K).compl₁₂ G W.subtype
  let E : (I → K) →ₗ[K] (↥d → K) := LinearMap.pi fun j =>
    ∑ i, (a i * w i j.val) • (LinearMap.proj i : (I → K) →ₗ[K] K)
  have hi : Function.Injective ((L.prod F).prod E) := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    have hx' : L.prod F x = 0 := congrArg Prod.fst hx
    have hl : L x = 0 := congrArg Prod.fst hx'
    have hf : F x = 0 := congrArg Prod.snd hx'
    have hE : E x = 0 := congrArg Prod.snd hx
    apply ha x hl
    have hv : (fun i => a i * x i) = 0 := by
      apply hw _ _ hsize
      intro j hj
      rcases mem_union.mp hj with hj|hj
      swap
      · have hh := congrFun hE ⟨j,hj⟩
        simp only [E,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
          LinearMap.proj_apply,smul_eq_mul,Pi.zero_apply] at hh
        exact (sum_congr rfl fun i _ => by rw [mul_right_comm]).trans hh
      refine ht (fun j => ∑ i, (a i * x i) * w i j) ?_ j hj
      intro y hy
      change four w a x u y = 0
      rw [← h x hl u hu y hy]
      let z : W := ⟨N u y,⟨⟨y,hy⟩,rfl⟩⟩
      exact LinearMap.congr_fun hf z
    exact fun i => congrFun hv i
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod,finrank_prod,finrank_pi,finrank_pi,finrank_pi,Fintype.card_coe,
    Subspace.dual_finrank_eq] at hk
  change _ ≤ Fintype.card A + finrank K W
  omega

end
end TruthMines.Results.BorderStrength
