import TruthMines.SliceProduct.Full
import TruthMines.CubicStrength.Extension
import TruthMines.CubicStrength.Counting

/-! On extension to the multiplication field itself, differences of
corresponding generators on the two sides become nilpotent. A common
subspace of three slots suffices to kill all multilinear products. -/

namespace TruthMines.SliceProduct
open Finset Module SharpSlice CubicStrength
open scoped TensorProduct
noncomputable section

variable {K L S I : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype S]
  [DecidableEq S] {m p d : ℕ}

theorem extended (D : L →ₗ[K] K) (b : Basis I K L) (x : S → I → L) :
    form (change L (mult S D b)) x =
      extend D (∏ i, assemble L (right K ∘ b) (x i)) := by
  simp only [form,change,mult,assemble,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.prod_sum,map_sum]
  refine sum_congr rfl fun f _ => ?_
  have hp : ∏ i, x i (f i) • right K (b (f i)) =
      (∏ i, x i (f i)) • right K (∏ i, b (f i)) := by
    simp [Algebra.smul_def,prod_mul_distrib]
  simp only [Function.comp_apply,hp,map_smul]
  have hr (y : L) : extend D (right K y) = algebraMap K L (D y) := by
    simp [right,extend_eval]
  rw [hr,smul_eq_mul,mul_comm]

theorem three [Algebra.IsAlgebraic K L] [Fact p.Prime] [CharP L p] [NeZero d] (hd : 3 ≤ d)
    (t : Fin (3*m) → L) (ht : ∀ i, ∃ a : K, t i ^ p = algebraMap K L a)
    (D : L →ₗ[K] K) (b : Basis I K L) (hb : ∀ j, b j ∈ IntermediateField.adjoin K (Set.range t)) :
    sliceRank (change L (mult (Fin d) D b)) ≤ 3 * (short m p).card := by
  let f := assemble L (right K ∘ b)
  let A := Algebra.adjoin L (Set.range (CubicStrength.shift K t))
  have hf (x : I → L) : f x ∈ A := A.sum_mem fun j _ => A.smul_mem (generated t _ (hb j)) _
  obtain ⟨U,hc,hu⟩ := high_space _ (shift_nil t ht) f hf
  let a : Fin d := ⟨0,by omega⟩
  let b' : Fin d := ⟨1,by omega⟩
  let c : Fin d := ⟨2,by omega⟩
  have ha : a ≠ b' := by simp [a,b']
  have hb' : a ≠ c := by simp [a,c]
  have hc' : b' ≠ c := by simp [b',c]
  let R : Finset (Fin d) := {a,b',c}
  let W : Box (Fin d) I L := fun i => if i ∈ R then U else ⊤
  refine sliceRank_le ⟨W,fun x hx => ?_,?_⟩
  · have hm (i) (hi : i ∈ R) : x i ∈ U := by simpa [W,hi] using hx i
    have hz : ∏ i ∈ R, f (x i) = 0 := by
      simpa [R,ha,hb',hc',mul_assoc] using hu _ (hm a (by simp [R])) _
        (hm b' (by simp [R])) _ (hm c (by simp [R]))
    have he := prod_dvd_prod_of_subset R univ (fun i => f (x i)) (subset_univ _)
    rw [hz,zero_dvd_iff] at he
    rw [extended]
    exact (congrArg (extend D) he).trans (map_zero _)
  · have he (i : Fin d) : Fintype.card I - finrank L (W i) =
        if i ∈ R then InseparableSlice.codim U else 0 := by
      by_cases hi : i ∈ R
      · rw [show W i = U by simp [W,hi],ite_eq_left hi]; rfl
      rw [show W i = ⊤ by simp [W,hi],ite_eq_right hi]
      simp
    rw [cost,sum_congr rfl (fun i _ => he i),sum_ite_mem,univ_inter,sum_const,
      smul_eq_mul,show R.card = 3 by simp [R,ha,hb',hc']]
    exact Nat.mul_le_mul_left _ hc

end
end TruthMines.SliceProduct
