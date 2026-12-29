module

public import TruthMines.Results.FewDistances.ThreeDistance64.LocalHeight
public import TruthMines.Results.FewDistances.ThreeDistance64.UniversalDirection

/-! # Local horizontal chords are parallel to a base edge -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D e : E} {r α β : ℝ} {lam : Fin 3 → ℝ}

/-- The local silhouette depends only on the direction line. -/
theorem LocalSilhouette.smul (L : LocalSilhouette P U D e) (s : ℝ) :
    LocalSilhouette P U D (s • e) := by
  have hs {p : E} (H : supportsAlong (bipyramidMarks P U D) p e) :
      supportsAlong (bipyramidMarks P U D) p (s • e) := by
    obtain ⟨f,hf,he,hp⟩ := H
    exact ⟨f,hf,by rw [map_smul,he,smul_zero],hp⟩
  refine ⟨hs L.upper,hs L.lower,?_⟩
  intro i
  rcases L.base i with h|h
  · exact Or.inl (hs h)
  · right
    intro y hy t he
    rw [smul_smul] at he
    exact h y hy (t*s) he

/-- The local norm and coordinate height bounds also hold after
reversing a chord of negative height. -/
theorem LocalSilhouette.nonzero_height_bounds
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    (t : Fin 3 → ℝ) (ht : ∑ i,t i=0) {z : ℝ} (hz : z≠0)
    (L : LocalSilhouette P U D (z • (U-D)+∑ i,t i • P i))
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤) :
    ∃ k : Fin 3, |z|+|t k|≤‖z • (U-D)+∑ i,t i • P i‖/r ∧
      min α β * |t k| / lam k≤|z| := by
  rcases lt_or_gt_of_ne hz with h|h
  · let t' (i : Fin 3) := -t i
    have ht' : ∑ i,t' i=0 := by simp [t',Finset.sum_neg_distrib,ht]
    have he : (-z) • (U-D)+∑ i,t' i • P i= -(z • (U-D)+∑ i,t i • P i) := by
      simp only [t',neg_smul,Finset.sum_neg_distrib,neg_add]
    have L' : LocalSilhouette P U D ((-z) • (U-D)+∑ i,t' i • P i) := by
      rw [he,← neg_one_smul ℝ]
      exact L.smul (-1)
    obtain ⟨k,hk,hk'⟩ := L'.positive_height_bounds M B t' ht' (neg_pos.mpr h) hU hD
    refine ⟨k,?_,?_⟩
    · simpa only [he,norm_neg,t',abs_neg,abs_of_neg h] using hk
    · simpa only [t',abs_neg,abs_of_neg h] using hk'
  · simpa only [abs_of_pos h] using L.positive_height_bounds M B t ht h hU hD

/-- An exactly horizontal local direction has one zero base coefficient. -/
theorem LocalSilhouette.exists_zero_coefficient_of_horizontal
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    (t : Fin 3 → ℝ) (ht : ∑ i,t i=0)
    (L : LocalSilhouette P U D (∑ i,t i • P i))
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤) :
    ∃ k,t k=0 := by
  by_contra! hne
  have hM : 0<triangleGauge t := (abs_pos.mpr (hne 0)).trans_le (abs_le_triangleGauge t 0)
  obtain ⟨σ,ε,s,_,hs,hs',h0,h1,h2⟩ := exists_standardized_triangle_coefficients t ht hM
  have hspos : 0<s := by linarith only [hs]
  have hslt : s<1 := by
    refine lt_of_le_of_ne hs' ?_
    intro he
    rw [he,sub_self,neg_zero,div_eq_zero_iff] at h2
    exact (mul_ne_zero (by intro hf; simp [hf] at h0) (hne (σ 2))) (h2.resolve_right hM.ne')
  let k := ε/triangleGauge t
  let i := σ 0
  let j := σ 1
  let l := σ 2
  let X := ∑ i,t i • P i
  let m := s • P j+(1-s) • P l
  have hm : k • X=P i-m := by
    unfold X
    rw [Finset.smul_sum,← Equiv.sum_comp σ (fun x => k • (t x • P x))]
    simp only [smul_smul,Fin.sum_univ_three]
    have h (i : Fin 3) : k*t (σ i)=ε*t (σ i)/triangleGauge t := by
      unfold k
      field_simp [hM.ne']
    rw [h,h,h,h0,h1,h2,one_smul]
    change P i+(-s) • P j+(-(1-s)) • P l=P i-m
    unfold m
    module
  have hBaseNe (i j : Fin 3) (hij : i≠j) : P i≠P j := by
    intro he
    have hh := M.base_dist i j hij
    rw [he,sub_self,norm_zero] at hh
    exact M.pos.ne' hh.symm
  have hP (i : Fin 3) : P i∈bipyramidMarks P U D := Or.inl (Set.mem_range_self i)
  rcases L.base i with ⟨f,hf,hfX,hfs⟩|hOut
  · have hF : f (P i)=s*f (P j)+(1-s)*f (P l) := by
      have H := congrArg (fun y : E => f y) hm
      have hfX' : f X=0 := hfX
      simp only [map_smul,hfX',smul_zero,map_sub,m,map_add,smul_eq_mul] at H
      linarith only [H]
    have hj : f (P j)=f (P i) := by
      refine le_antisymm (hfs _ (hP j)) ?_
      by_contra! hn
      have h1 := mul_lt_mul_of_pos_left hn hspos
      have h2 := mul_le_mul_of_nonneg_left (hfs _ (hP l)) (sub_nonneg.mpr hs')
      have hh := add_lt_add_of_lt_of_le h1 h2
      rw [← hF,show s*f (P i)+(1-s)*f (P i)=f (P i) by ring] at hh
      exact lt_irrefl _ hh
    have hl : f (P l)=f (P i) := by
      refine le_antisymm (hfs _ (hP l)) ?_
      by_contra! hn
      have h1 := mul_lt_mul_of_pos_left hn (sub_pos.mpr hslt)
      have hh : s*f (P j)+(1-s)*f (P l)<s*f (P i)+(1-s)*f (P i) :=
        add_lt_add_of_le_of_lt (by rw [hj]) h1
      rw [← hF,show s*f (P i)+(1-s)*f (P i)=f (P i) by ring] at hh
      exact lt_irrefl _ hh
    have hAll (x : Fin 3) : f (P x)=f (P i) := by
      obtain ⟨y,rfl⟩ := σ.surjective x
      fin_cases y
      · rfl
      · exact hj
      · exact hl
    have hBal : β*f U+α*f D=f (P i) := by
      have hh := congrArg (fun x : E => f x) B.balance
      simpa only [map_add,map_smul,map_sum,smul_eq_mul,hAll,← Finset.sum_mul,B.base_sum,one_mul] using hh
    have hFU : f U=f (P i) := by
      refine le_antisymm (hfs _ (Or.inr (by simp))) ?_
      by_contra! hn
      have h1 := mul_lt_mul_of_pos_left hn B.down_pos
      have h2 := mul_le_mul_of_nonneg_left (hfs D (Or.inr (by simp))) B.up_pos.le
      have h3 := congrArg (fun a : ℝ => a*f (P i)) B.apex_sum
      linarith only [hBal,h1,h2,h3]
    obtain ⟨x,hx⟩ := hf
    apply hx
    apply LinearMap.mem_ker.mp
    have hker : Submodule.span ℝ (Set.range (fun i => P i-U)) ≤ LinearMap.ker f.toLinearMap :=
      Submodule.span_le.mpr (by
        rintro _ ⟨j,rfl⟩
        apply LinearMap.mem_ker.mpr
        change f (P j-U)=0
        rw [map_sub,hAll,hFU,sub_self])
    exact hker (hU.symm ▸ (Submodule.mem_top : x∈(⊤ : Submodule ℝ E)))
  · let w : Fin 2 → ℝ := ![s,1-s]
    let A : Fin 2 → E := ![P j,P l]
    have hwp (x : Fin 2) : 0≤w x := by fin_cases x; exact hspos.le; exact sub_nonneg.mpr hs'
    have hws : ∑ x,w x=1 := by rw [Fin.sum_univ_two]; change s+(1-s)=1; ring
    have hAM (x : Fin 2) : A x∈bipyramidMarks P U D \ {P i} := by
      fin_cases x
      · exact ⟨hP j,fun he => hBaseNe j i (fun h => (by decide : (1:Fin 3)≠0) (σ.injective h))
          (Set.mem_singleton_iff.mp he)⟩
      · exact ⟨hP l,fun he => hBaseNe l i (fun h => (by decide : (2:Fin 3)≠0) (σ.injective h))
          (Set.mem_singleton_iff.mp he)⟩
    have hAvg : (∑ x,w x • A x)=m := by rw [Fin.sum_univ_two]; rfl
    exact hOut m (mem_convexHull_of_exists_fintype w A hwp hws hAM hAvg) k hm.symm

end TruthMines.FewDistances.ThreeDistance64
