module

public import TruthMines.Results.MatrixSubrank.Rows

/-! Infinitesimal row operations inside the support of a kernel. -/

@[expose] public section

open Finset Module

namespace TruthMines.Results.MatrixSubrank
noncomputable section

variable {K F J L R : Type} [Field K] [Field F] [Fintype R]

variable [DecidableEq J]

/-- Every elementary row operation can be performed infinitesimally
on the entire family with the same derivation. -/
def Mobile (A : R → Matrix J L F) : Prop :=
  ∀ u v : J, ∃ d : Motion F, ∀ i j a, d.D (A i j a) = if j = u then A i v a else 0

omit [Fintype R] in
theorem mobile_act [Fintype J] {f : K →+* F} {G : Matrix J J F} (hg : Free f G)
    (A : R → Matrix J L K) : Mobile (fun i => G * (A i).map f) := by
  intro u v
  obtain ⟨d,hc,hd⟩ := hg (Matrix.single u v 1 * G)
  refine ⟨d,fun i j a => ?_⟩
  have he (k : J) : d.D (G j k) = if j = u then G v k else 0 := by
    change G.map d.D j k = _
    rw [hd]
    by_cases hj : j = u
    · subst j
      simp [Matrix.single_mul_apply_same]
    · rw [ite_eq_right hj,Matrix.single_mul_apply_of_ne _ _ _ _ _ hj]
  simp only [Matrix.mul_apply,Matrix.map_apply,map_sum,d.product,hc,he]
  by_cases hj : j = u <;> simp [hj]

def restricted (A : R → Matrix J L F) (s : Finset J) :=
  (rows A s).domRestrict (onSet F (used A s))

private theorem variation {A : R → Matrix J L F} (h : Mobile A) (s : Finset J) (v : J)
    (u : s) (x : R → F) (hx : x ∈ (rows A s).ker) :
    Pi.single u (row A v x) ∈ (restricted A s).range := by
  obtain ⟨d,hd⟩ := h u.val v
  let y (i : R) := -d.D (x i)
  have hy : y ∈ onSet F (used A s) := by
    intro i hi
    have hz : x i = 0 := kernel_supported A s hx i hi
    simp [y,hz]
  refine ⟨⟨y,hy⟩,?_⟩
  funext j a
  change row A j.val y a = _
  have hz : ∑ i, x i * A i j.val a = 0 :=
    congrFun ((mem_kernel A s x).mp hx _ j.property) a
  have ht := congrArg d.D hz
  rw [map_zero,map_sum] at ht
  simp only [d.product,hd,sum_add_distrib] at ht
  rw [row_apply,Pi.single_apply]
  simp only [y,neg_mul,sum_neg_distrib,← eq_neg_of_add_eq_zero_left ht]
  by_cases hj : j = u
  · subst j
    simp [row_apply]
  · simp [hj,show j.val ≠ u.val from fun he => hj (Subtype.ext he)]

private theorem copies {A : R → Matrix J L F} (h : Mobile A) (s : Finset J) (v : J) :
    s.card * finrank F (nextRow A s v).range ≤ finrank F (restricted A s).range := by
  let W := (nextRow A s v).range
  let e : (s → W) →ₗ[F] (s → L → F) :=
    LinearMap.pi fun u => W.subtype ∘ₗ LinearMap.proj u
  have he (w : s → W) : e w ∈ (restricted A s).range := by
    have hw : e w = ∑ u, Pi.single u (w u).val := by
      ext j a
      simp [Finset.sum_apply,Pi.single_apply,ite_apply,e]
    rw [hw]
    apply Submodule.sum_mem
    intro u _
    obtain ⟨x,hx⟩ := (w u).property
    rw [← hx]
    exact variation h s v u x.val x.property
  have hi : Function.Injective (e.codRestrict _ he) := by
    intro x y heq
    funext j
    exact Subtype.ext (congrFun (congrArg Subtype.val heq) j)
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi_fintype] at hb
  simpa only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] using hb

theorem support_step {A : R → Matrix J L F} (h : Mobile A) (s : Finset J) (v : J) :
    (s.card + 1) * nullity A s ≤ (used A s).card + s.card * nullity A (insert v s) := by
  have he : finrank F (restricted A s).ker = nullity A s := by
    rw [restricted,LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype,inf_eq_right.mpr (kernel_supported A s)]
    rfl
  have hb := (restricted A s).finrank_range_add_finrank_ker
  rw [he] at hb
  have ht := (Nat.add_le_add_right (copies h s v) (nullity A s)).trans
    (hb.le.trans (dim_onSet F (used A s)))
  rw [add_mul,one_mul]
  conv_lhs => lhs; rhs; rw [← next_rank A s v]
  rw [mul_add,add_right_comm]
  exact Nat.add_le_add_right ht _

end
end TruthMines.Results.MatrixSubrank
