module

public import TruthMines.Results.FewDistances.ThreeDistance64.LocalNegativeArrays

/-! # A local chord has the two selected-coordinate height bounds -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {α β r : ℝ} {lam : Fin 3 → ℝ}

private theorem scaled_apex_witness
    (M : EquilateralBipyramid P U D r) {d V : E}
    (hd : d∈bipyramidMarks P U D) {u : Fin 3 → ℝ} {i j k : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (hj : u j≤0) (hk : 0≤u k)
    (hU : ∑ l,u l=1) {κ : ℝ} (hκ : 0≤κ)
    (hdi : ‖P i-d‖=r) (hV : V=κ • ∑ l,u l • (P l-d)) :
    κ*(1-u k)≤‖V‖/r := by
  have hP (l : Fin 3) : P l∈bipyramidMarks P U D := Or.inl (Set.mem_range_self l)
  obtain ⟨f,hfi,hfn,hf⟩ := unit_eval_on_frame M.pos (hP i) hd hdi M.diameter
  have hVf : f V=κ*(u i+u j*f (P j-d)+u k*f (P k-d)) := by
    rw [hV,fin3_sum_of_distinct (fun l => u l • (P l-d)) hij hik hjk]
    simp only [map_smul,map_add,smul_eq_mul,hfi,mul_one]
  rw [fin3_sum_of_distinct u hij hik hjk] at hU
  have hkl : u i+u j=1-u k := by linarith only [hU]
  have hJ := mul_le_mul_of_nonpos_left (hf _ (hP j)).2 hj
  have hK := mul_nonneg hk (hf _ (hP k)).1
  have hbound : u i+u j≤u i+u j*f (P j-d)+u k*f (P k-d) := by linarith only [hJ,hK]
  calc
    _ = κ*(u i+u j) := by rw [hkl]
    _ ≤ κ*(u i+u j*f (P j-d)+u k*f (P k-d)) := mul_le_mul_of_nonneg_left hbound hκ
    _ = f V := hVf.symm
    _ ≤ _ := hfn V

/-- A local positive-height chord admits one distinguished base
coordinate giving both a height bound and an improved norm bound. -/
theorem LocalSilhouette.positive_height_bounds
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    (t : Fin 3 → ℝ) (ht : ∑ i,t i=0) {z : ℝ} (hz : 0<z)
    (L : LocalSilhouette P U D (z • (U-D)+∑ i,t i • P i))
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤) :
    ∃ k : Fin 3, z+|t k|≤‖z • (U-D)+∑ i,t i • P i‖/r ∧
      min α β * |t k| / lam k≤z := by
  let X := z • (U-D)+∑ i,t i • P i
  let γ (i : Fin 3) := t i/z
  let w := tiltAxis P U D γ
  let a (i : Fin 3) := lam i-α*γ i
  let b (i : Fin 3) := lam i+β*γ i
  have hγ : ∑ i,γ i=0 := by simp only [γ,← Finset.sum_div,ht,zero_div]
  have ha : ∑ i,a i=1 := by
    simp only [a,Finset.sum_sub_distrib,← Finset.mul_sum,hγ,mul_zero,sub_zero,B.base_sum]
  have hb : ∑ i,b i=1 := by
    simp only [b,Finset.sum_add_distrib,← Finset.mul_sum,hγ,mul_zero,add_zero,B.base_sum]
  have hX : z • w=X := direction_eq_height_smul_tiltAxis (P := P) (U := U) (D := D) t hz.ne'
  have hUa : α • (-w)=∑ i,a i • (P i-U) := B.upper_tilt_identity γ hγ
  have hDb : β • w=∑ i,b i • (P i-D) := B.lower_tilt_identity γ hγ
  have hw : w=z⁻¹ • X := by rw [← hX,smul_smul,inv_mul_cancel₀ hz.ne',one_smul]
  have hE₁ : (∑ i,a i • P i)-U=(-(α/z)) • X := by
    have hu := hUa
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,ha,one_smul] at hu
    rw [← hu,hw,show α • (-(z⁻¹ • X))=(-(α/z)) • X by rw [div_eq_mul_inv]; module]
  have hE₂ : (∑ i,b i • P i)-D=(β/z) • X := by
    have hd := hDb
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hb,one_smul] at hd
    rw [← hd,hw,smul_smul,div_eq_mul_inv]
  have hPi : Function.Injective P := by
    intro i j hh
    by_contra hn
    have hdist := M.base_dist i j hn
    rw [hh,sub_self,norm_zero] at hdist
    linarith only [hdist,M.pos]
  have hUM : U∈bipyramidMarks P U D := Or.inr (by simp)
  have hDM : D∈bipyramidMarks P U D := Or.inr (by simp)
  have hUne (j : Fin 3) : U≠P j := by
    intro he
    have hi := M.base_upper j
    rw [he,sub_self,norm_zero] at hi
    exact M.pos.ne' hi.symm
  have hDne (j : Fin 3) : D≠P j := by
    intro he
    have hi := M.base_lower j
    rw [he,sub_self,norm_zero] at hi
    exact M.pos.ne' hi.symm
  have haNeg (i j : Fin 3) (hij : i≠j) : ¬(a i<0 ∧ a j<0) :=
    L.no_two_negative_weights a ha hUM hUne hPi hU (-(α/z)) hE₁ hij
  have hbNeg (i j : Fin 3) (hij : i≠j) : ¬(b i<0 ∧ b j<0) :=
    L.no_two_negative_weights b hb hDM hDne hPi hD (β/z) hE₂ hij
  have hnon := L.apex_arrays_not_all_positive B t ht hz hU hD
  push Not at hnon
  have hc (i : Fin 3) : β*a i+α*b i=lam i := by
    calc
      _ = (α+β)*lam i := by simp only [a,b]; ring
      _ = _ := by rw [B.apex_sum,one_mul]
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hak,hbk⟩ := exists_local_apex_indices a b lam
    B.up_pos.le B.down_pos.le B.base_pos hc hnon.1 hnon.2 haNeg hbNeg
  have hFirst : (z/β)*(1-lam k)-t k≤‖X‖/r := by
    have he : X=(z/β) • ∑ l,b l • (P l-D) := by
      rw [← hDb,smul_smul,div_mul_cancel₀ _ B.down_pos.ne',hX]
    have hh := scaled_apex_witness M hDM hij hik hjk hj hbk hb
      (div_nonneg hz.le B.down_pos.le) (M.base_lower i) he
    convert hh using 1
    change (z/β)*(1-lam k)-t k=(z/β)*(1-(lam k+β*(t k/z)))
    field_simp [hz.ne',B.down_pos.ne'] <;> ring
  have hSecond : (z/α)*(1-lam k)+t k≤‖X‖/r := by
    have he : -X=(z/α) • ∑ l,a l • (P l-U) := by
      rw [← hUa,smul_smul,div_mul_cancel₀ _ B.up_pos.ne',smul_neg,hX]
    have hh := scaled_apex_witness M hUM hij.symm hjk hik hi hak ha
      (div_nonneg hz.le B.up_pos.le) (M.base_upper j) he
    rw [norm_neg] at hh
    convert hh using 1
    change (z/α)*(1-lam k)+t k=(z/α)*(1-(lam k-α*(t k/z)))
    field_simp [hz.ne',B.up_pos.ne'] <;> ring
  have hCtrl := local_height_from_apex_witnesses B.up_pos B.down_pos (B.base_pos k)
    hz.le B.apex_sum (B.base_le_up k) (B.base_le_down k)
    (by simpa only [a,γ,mul_div_assoc] using hak)
    (by simpa only [b,γ,mul_div_assoc] using hbk) hz hFirst hSecond
  exact ⟨k,hCtrl⟩

end TruthMines.FewDistances.ThreeDistance64
