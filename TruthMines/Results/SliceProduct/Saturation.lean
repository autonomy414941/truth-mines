module

public import TruthMines.Results.SliceProduct.Optimal

/-! Scale one leg by a nonzero extension scalar and another by its inverse.
Rigidity forces an optimal ground-field product to be linear over the extension. -/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Finset Module Core.Algebra.SliceRank
open scoped Classical
noncomputable section

variable {K L S I : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype S]
  [DecidableEq S] {D : L →ₗ[K] K} {B : (S → I) → L}

theorem scale (B : (S → I) → L) (a : S → L) (x : S → I → L) :
    form B (fun k => a k • x k) = (∏ k, a k) * form B x := by
  simp only [form,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [FiniteDimensional K L] {U : Family S I K L} {j : S}

theorem Best.scale_pair (h : Best D B j U) {i : S} (hne : i ≠ j) (a : L) (ha : a ≠ 0) :
    (∀ x ∈ U i, a • x ∈ U i) ∧ (∀ x ∈ U j, a⁻¹ • x ∈ U j) := by
  let w (k : S) := (if k = i then a else 1) * (if k = j then a⁻¹ else 1)
  have hw (k) : w k ≠ 0 := by
    unfold w
    split_ifs <;> simp [ha]
  have hp : ∏ k, w k = 1 := by
    unfold w
    rw [prod_mul_distrib,Fintype.prod_ite_eq' i (fun _ => a),
      Fintype.prod_ite_eq' j (fun _ => a⁻¹),mul_inv_cancel₀ ha]
  let e (k) := (LinearEquiv.smulOfNeZero L (I → L) (w k) (hw k)).restrictScalars K
  let V (k) := (U k).map (e k).toLinearMap
  have hv : Zero D B V := by
    intro x hx
    choose y hy hx' using fun k => Submodule.mem_map.mp (hx k)
    have he : x = fun k => w k • y k := funext fun k => (hx' k).symm
    rw [he,scale,hp,one_mul]
    exact h.vanish _ hy
  have he (k) (hi : k ≠ i) (hj : k ≠ j) : V k = U k := by
    have hh : (e k).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change w k • x = x
      rw [show w k = 1 by simp [w,hi,hj],one_smul]
    unfold V
    rw [hh,Submodule.map_id]
  have hd (k) : finrank K (V k) = finrank K (U k) := (e k).finrank_map_eq _
  obtain ⟨hi,hj⟩ := h.rigid hne hv hd he
  constructor
  · intro x hx
    apply hi
    refine Submodule.mem_map.mpr ⟨x,hx,?_⟩
    change w i • x = _
    simp [w,hne]
  · intro x hx
    rw [← hj]
    refine Submodule.mem_map.mpr ⟨x,hx,?_⟩
    change w j • x = _
    simp [w,hne.symm]

variable [Nontrivial S]

theorem Best.closed (h : Best D B j U) (k : S) (a : L) (x : I → L) (hx : x ∈ U k) :
    a • x ∈ U k := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hk : k = j
  · subst k
    obtain ⟨i,hi⟩ := exists_ne j
    simpa using (h.scale_pair hi a⁻¹ (inv_ne_zero ha)).2 x hx
  exact (h.scale_pair hk a ha).1 x hx

theorem Best.lift (h : Best D B j U) (hD : D ≠ 0) :
    ∃ V : Box S I L, Vanishes B V ∧ (fun k => (V k).restrictScalars K) = U := by
  let V (k : S) : Submodule L (I → L) := {
    carrier := U k
    add_mem' := fun hx hy => (U k).add_mem hx hy
    zero_mem' := (U k).zero_mem
    smul_mem' := fun a _ hx => h.closed k a _ hx }
  refine ⟨V,fun x hx => ?_,rfl⟩
  by_contra ht
  apply hD
  ext b
  let a (k : S) := if k = j then b / form B x else 1
  have hw := h.vanish (fun k => a k • x k) (fun k => h.closed k _ _ (hx k))
  rw [scale,show ∏ k, a k = b / form B x by simp [a],div_mul_cancel₀ _ ht] at hw
  exact hw

end
end TruthMines.Results.SliceProduct
