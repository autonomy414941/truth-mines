module

public import TruthMines.Results.FewDistances.ThreeDistance64.LocalSilhouette

/-! # A source silhouette excludes two negative weights at either apex -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

theorem fin3_cover_of_distinct (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∀ l : Fin 3,l=i ∨ l=j ∨ l=k :=
  (by decide : ∀ i j k : Fin 3,i≠j → i≠k → j≠k → ∀ l,l=i ∨ l=j ∨ l=k) i j k hij hik hjk

theorem fin3_sum_of_distinct {M : Type*} [AddCommMonoid M]
    (f : Fin 3 → M) {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∑ l,f l)=f i+f j+f k := by
  have hS : ({i,j,k} : Finset (Fin 3))=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro l
    simpa only [Finset.mem_insert,Finset.mem_singleton] using fin3_cover_of_distinct i j k hij hik hjk l
  rw [← hS,Finset.sum_insert (by simp [hij,hik]),Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton,add_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_eval_pos_of_eval_nonzero (f : StrongDual ℝ E) (h : ∃ x,f x≠0) :
    ∃ x,0<f x := by
  obtain ⟨x,hx⟩ := h
  rcases lt_or_gt_of_ne hx with hx|hx
  · exact ⟨-x,by rw [map_neg]; exact neg_pos.mpr hx⟩
  · exact ⟨x,hx⟩

private theorem no_strict_local_weighted_average
    {S : Set E} {p e : E} (L : supportsAlong S p e ∨ outsideHullAlong S p e)
    (A : Fin 3 → E) (w : Fin 3 → ℝ) (hA : ∀ i,A i∈S \ {p})
    (hw : ∀ i,0<w i) (hW : ∑ i,w i=1)
    (hspan : Submodule.span ℝ (Set.range (fun i => A i-p))=⊤)
    (δ : ℝ) :
    (∑ i,w i • A i)-p≠δ • e := by
  intro he
  rcases L with ⟨f,hf,hfe,hfs⟩|hout
  · have hnon (i : Fin 3) : 0≤(-f) (A i-p) := by
      change 0≤ -(f (A i-p))
      rw [map_sub]
      linarith only [hfs _ (hA i).1]
    have hh : (1:ℝ) • (δ • e)=∑ i,w i • (A i-p) := by
      simp only [one_smul,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hW]
      exact he.symm
    have hfN : ∃ x,(-f) x≠0 := by
      obtain ⟨x,hx⟩ := hf
      exact ⟨x,neg_ne_zero.mpr hx⟩
    have hh' := positive_direction_of_strict_weighted_support (-f) (fun i => A i-p)
      w (by norm_num) hh hw hnon hspan (exists_eval_pos_of_eval_nonzero _ hfN)
    change 0< -(f (δ • e)) at hh'
    rw [map_smul,hfe,smul_zero,neg_zero] at hh'
    exact (lt_irrefl _ hh')
  · have hmem : (∑ i,w i • A i)∈convexHull ℝ (S \ {p}) :=
      mem_convexHull_of_exists_fintype w A (fun i => (hw i).le) hW hA rfl
    exact hout _ hmem (-δ) (by rw [neg_smul,← he]; abel)

private theorem span_from_opposite_anchor {P : Fin 3 → E} {U : E} {i j k : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤) :
    Submodule.span ℝ (Set.range ![U-P k,P i-P k,P j-P k])=⊤ := by
  let L := Submodule.span ℝ (Set.range ![U-P k,P i-P k,P j-P k])
  have hL0 : U-P k∈L := Submodule.subset_span ⟨0,rfl⟩
  have hL1 : P i-P k∈L := Submodule.subset_span ⟨1,rfl⟩
  have hL2 : P j-P k∈L := Submodule.subset_span ⟨2,rfl⟩
  apply top_unique
  rw [← hU]
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  change P l-U∈L
  rcases fin3_cover_of_distinct i j k hij hik hjk l with h|h|h
  · subst l
    exact (show (P i-P k)-(U-P k)=P i-U by abel) ▸ L.sub_mem hL1 hL0
  · subst l
    exact (show (P j-P k)-(U-P k)=P j-U by abel) ▸ L.sub_mem hL2 hL0
  · subst l
    exact (show -(U-P k)=P k-U by abel) ▸ L.neg_mem hL0

variable {P : Fin 3 → E} {U D e : E}

/-- Two negative projected weights would make the third base mark
a strictly positive average of the apex and the other bases. -/
theorem LocalSilhouette.no_two_negative_weights
    (L : LocalSilhouette P U D e) (a : Fin 3 → ℝ) (hSum : ∑ l,a l=1)
    {A : E} (hAS : A∈bipyramidMarks P U D) (hAne : ∀ j,A≠P j)
    (hBne : Function.Injective P)
    (hSpan : Submodule.span ℝ (Set.range (fun i => P i-A))=⊤)
    (θ : ℝ) (hAvg : (∑ l,a l • P l)-A=θ • e)
    {i j : Fin 3} (hij : i≠j) : ¬(a i<0 ∧ a j<0) := by
  intro ⟨hi,hj⟩
  obtain ⟨k,hik,hjk⟩ :=
    (by decide : ∀ i j : Fin 3,∃ k,i≠k ∧ j≠k) i j
  rw [fin3_sum_of_distinct a hij hik hjk] at hSum
  rw [fin3_sum_of_distinct (fun l => a l • P l) hij hik hjk] at hAvg
  have hk : 0<a k := by linarith only [hi,hj,hSum]
  let Z : Fin 3 → E := ![A,P i,P j]
  let w : Fin 3 → ℝ := ![1/a k,-a i/a k,-a j/a k]
  have hZM (l : Fin 3) : Z l∈bipyramidMarks P U D \ {P k} := by
    fin_cases l
    · exact ⟨hAS,fun h => hAne k (Set.mem_singleton_iff.mp h)⟩
    · exact ⟨Or.inl (Set.mem_range_self i),fun h => hik (hBne (Set.mem_singleton_iff.mp h))⟩
    · exact ⟨Or.inl (Set.mem_range_self j),fun h => hjk (hBne (Set.mem_singleton_iff.mp h))⟩
  have hwp (l : Fin 3) : 0<w l := by
    fin_cases l
    · exact div_pos one_pos hk
    · exact div_pos (neg_pos.mpr hi) hk
    · exact div_pos (neg_pos.mpr hj) hk
  have hwS : ∑ l,w l=1 := by
    rw [Fin.sum_univ_three]
    change 1/a k+(-a i)/a k+(-a j)/a k=1
    field_simp [hk.ne']
    linarith only [hSum]
  have hWspan : Submodule.span ℝ (Set.range (fun l => Z l-P k))=⊤ := by
    have hh : (fun l => Z l-P k)=![A-P k,P i-P k,P j-P k] := by
      funext l
      fin_cases l <;> rfl
    rw [hh]
    exact span_from_opposite_anchor hij hik hjk hSpan
  have hZ : (∑ l,w l • Z l)-P k=(-θ/a k) • e := by
    have hc : a k • P k=A+θ • e-a i • P i-a j • P j := by
      have hh := congrArg (fun x : E => x+A-a i • P i-a j • P j) hAvg
      calc
        _ = ((a i • P i+a j • P j+a k • P k)-A)+A-a i • P i-a j • P j := by abel
        _ = _ := by rw [hh]; abel
    have hk0 : (a k)⁻¹*a k=1 := inv_mul_cancel₀ hk.ne'
    have hc' := congrArg (fun x : E => (a k)⁻¹ • x) hc
    simp only [smul_add,smul_sub,smul_smul,hk0,one_smul] at hc'
    rw [Fin.sum_univ_three]
    change (1/a k) • A+(-a i/a k) • P i+(-a j/a k) • P j-P k=(-θ/a k) • e
    rw [hc']
    simp only [div_eq_inv_mul]
    module
  exact no_strict_local_weighted_average (L.base k) Z w hZM hwp hwS hWspan (-θ/a k) hZ

end TruthMines.FewDistances.ThreeDistance64
