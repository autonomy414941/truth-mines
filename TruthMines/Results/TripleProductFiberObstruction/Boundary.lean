/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.RootPivots

/-!
# Excluding the boundary on a shell

For the leading columns u,v choose |uᵢ| maximal. The second root
implies |d bₖ| ≥ δ for d = vⱼ − vᵢ uⱼ / uᵢ at some j and k.
The functional (eⱼ − (uⱼ / uᵢ)eᵢ)/d works for the first root,
giving |uᵢ| ≥ δ |d|. Thus |minorᵢⱼ bₖ²| ≥ δ³.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix

variable {δ : ℝ} {P : G 4}

private lemma max_col (P : G 4) :
    ∃ i, P⁻¹.val i 0 ≠ 0 ∧ ∀ j, ‖P⁻¹.val j 0‖ ≤ ‖P⁻¹.val i 0‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖P⁻¹.val i 0‖) Finset.univ_nonempty
  refine ⟨i,?_,fun j => hi j (Finset.mem_univ _)⟩
  intro he
  have hz : P⁻¹.val.col 0 = 0 := by
    funext j
    have h := hi j (Finset.mem_univ _)
    rw [he,norm_zero] at h
    exact norm_le_zero_iff.mp h
  have h := col_change P 0
  rw [hz,mulVec_zero] at h
  have hh := congrFun h 0
  simp at hh

private def separator (i j : Fin 4) (a d : K) : Vec 4 :=
  d⁻¹ • (Pi.single j (1 : K) - a • Pi.single i 1)

private lemma separator_apply (i j : Fin 4) (a d : K) (k : Fin 4) :
    (separator i j a d ᵥ* P⁻¹.val) k = d⁻¹ * (P⁻¹.val j k - a * P⁻¹.val i k) := by
  rw [separator,Matrix.smul_vecMul,sub_vecMul,Matrix.smul_vecMul,single_one_vecMul,
    single_one_vecMul]
  rfl

private lemma separator_bound (i j : Fin 4) {a d : K} (k : Fin 4)
    (ha : ‖a‖ ≤ 1) : ‖separator i j a d k‖ ≤ ‖d‖⁻¹ := by
  rw [separator,Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv]
  apply mul_le_of_le_one_right (by positivity)
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [Pi.single_apply]
    split <;> simp
  · rw [norm_neg,Pi.single_apply]
    split
    · rwa [mul_one]
    · simp

private lemma combine (hδ : 0 < δ) (u d b : K)
    (hu : δ * ‖d‖ ≤ ‖u‖) (hb : δ ≤ ‖d*b‖) :
    δ^3 ≤ ‖u*d * b^2‖ := by
  rw [norm_mul] at hb
  rw [norm_mul, norm_mul, norm_pow]
  calc
    _ = δ * δ^2 := by ring
    _ ≤ δ * (‖d‖ * ‖b‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hb _) hδ.le
    _ = (δ * ‖d‖) * ‖d‖ * ‖b‖^2 := by ring
    _ ≤ _ := by gcongr

public theorem rank_four (hδ : 0 < δ) (h : Detects δ P) : away₄ (δ^3) P := by
  obtain ⟨i,hi,hmax⟩ := max_col P
  obtain ⟨j,k,hjk⟩ := second_pivot h (P⁻¹.val i 1 / P⁻¹.val i 0)
  let a := P⁻¹.val j 0 / P⁻¹.val i 0
  let d := P⁻¹.val j 1 - a * P⁻¹.val i 1
  have hd : δ ≤ ‖d * P.val 2 k‖ := by
    unfold d a
    rwa [div_mul_eq_mul_div,mul_comm (P⁻¹.val j 0),← div_mul_eq_mul_div]
  have hd' : d ≠ 0 := by
    intro he
    rw [he,zero_mul,norm_zero] at hd
    exact hδ.not_ge hd
  have ha : ‖a‖ ≤ 1 := by
    unfold a
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hi)).mpr (hmax j)
  obtain ⟨r,s,hrs⟩ := first_pivot h (separator i j a d)
    (by rw [separator_apply,show a * P⁻¹.val i 0 = _ from div_mul_cancel₀ _ hi,
      sub_self,mul_zero])
    (by rw [separator_apply]; exact inv_mul_cancel₀ hd')
  have hu : δ * ‖d‖ ≤ ‖P⁻¹.val i 0‖ := by
    rw [← le_div_iff₀ (norm_pos_iff.mpr hd'),div_eq_mul_inv]
    rw [norm_mul] at hrs
    exact hrs.trans (mul_le_mul (hmax r) (separator_bound i j s ha)
      (norm_nonneg _) (norm_nonneg _))
  have he : minor P i j = P⁻¹.val i 0 * d := by
    unfold minor d a
    field_simp
  exact ⟨i,j,k,by rw [he]; exact combine hδ _ _ _ hu hd⟩

end TruthMines.Results.TripleProductFiberObstruction.Chart
