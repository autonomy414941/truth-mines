module

public import TruthMines.Results.FewDistances.ThreeDistance64.SourceAngularPatch
public import TruthMines.Results.FewDistances.ThreeDistance64.ApexArrays

/-! # Chord silhouettes constrain the two projected apex arrays -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A chord direction leaves a nonzero supporting form at a source. -/
def supportsAlong (S : Set E) (p e : E) : Prop :=
  ∃ f : StrongDual ℝ E, (∃ v,f v≠0) ∧ f e=0 ∧ (∀ x∈S,f x≤f p)

/-- The selected base mark is strictly exterior to the projected
hull of the other sources, expressed without choosing coordinates. -/
def outsideHullAlong (S : Set E) (p e : E) : Prop :=
  ∀ y∈convexHull ℝ (S \ {p}),∀ t : ℝ,p-y≠t • e

/-- All sources support a local chord, except that a base may instead
be strictly exterior to the other projected sources. -/
structure LocalSilhouette (P : Fin 3 → E) (U D e : E) : Prop where
  upper : supportsAlong (bipyramidMarks P U D) U e
  lower : supportsAlong (bipyramidMarks P U D) D e
  base : ∀ i,supportsAlong (bipyramidMarks P U D) (P i) e ∨
    outsideHullAlong (bipyramidMarks P U D) (P i) e

variable {P : Fin 3 → E} {U D : E} {α β : ℝ} {lam : Fin 3 → ℝ}

/-- The exterior of a large group meets the local silhouette condition
for every target chord. -/
theorem localSilhouette_of_all_exterior_supports {S : Set E} {x y : E}
    (hSource : bipyramidMarks P U D⊆S)
    (h : ∀ p∈bipyramidMarks P U D,∃ f : StrongDual ℝ E, ‖f‖≤1 ∧ f (x-y)=0 ∧
      (∀ z∈S,f z≤f p) ∧ 0<f (p-(1/2 : ℝ) • (x+y))) :
    LocalSilhouette P U D (x-y) := by
  have hs (p : E) (hp : p∈bipyramidMarks P U D) : supportsAlong (bipyramidMarks P U D) p (x-y) := by
    obtain ⟨f,_,hxy,hf,hp⟩ := h p hp
    exact ⟨f,⟨_,hp.ne'⟩,hxy,fun z hz => hf z (hSource hz)⟩
  exact ⟨hs U (Or.inr (by simp)),hs D (Or.inr (by simp)),
    fun i => Or.inl (hs (P i) (Or.inl (Set.mem_range_self i)))⟩

theorem direction_eq_height_smul_tiltAxis (t : Fin 3 → ℝ) {z : ℝ} (hz : z≠0) :
    z • tiltAxis P U D (fun i => t i/z)=z • (U-D)+∑ i,t i • P i := by
  simp only [tiltAxis,smul_add,Finset.smul_sum,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  field_simp [hz]

/-- When a local direction has positive height, neither projected
apex can lie in the open base triangle. -/
theorem LocalSilhouette.apex_arrays_not_all_positive
    (B : BipyramidBalance P U D lam α β)
    (t : Fin 3 → ℝ) (ht : ∑ i,t i=0) {z : ℝ} (hz : 0<z)
    (L : LocalSilhouette P U D (z • (U-D)+∑ i,t i • P i))
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤) :
    (¬∀ i,0<lam i-α*(t i/z)) ∧ ¬∀ i,0<lam i+β*(t i/z) := by
  let γ (i : Fin 3) := t i/z
  have hγ : ∑ i,γ i=0 := by simp only [γ,← Finset.sum_div,ht,zero_div]
  let w := tiltAxis P U D γ
  have hw (f : StrongDual ℝ E) (hf : f (z • (U-D)+∑ i,t i • P i)=0) : f w=0 := by
    have hh := congrArg (fun x : E => f x) (direction_eq_height_smul_tiltAxis (P := P) (U := U) (D := D) t hz.ne')
    have hh' : f (z • w)=0 := hh.trans hf
    rw [map_smul,smul_eq_mul] at hh'
    exact (mul_eq_zero.mp hh').resolve_left hz.ne'
  have hP (i : Fin 3) : P i∈bipyramidMarks P U D := Or.inl (Set.mem_range_self i)
  constructor
  · intro h
    obtain ⟨f,hfn,hfe,hfs⟩ := L.upper
    have hnon (i : Fin 3) : 0≤(-f) (P i-U) := by
      change 0 ≤ -(f (P i-U))
      rw [map_sub]
      linarith only [hfs _ (hP i)]
    have hv : ∃ y,0<(-f) y := by
      obtain ⟨y,hy⟩ := hfn
      rcases lt_or_gt_of_ne hy with hlt|hgt
      · exact ⟨y,neg_pos.mpr hlt⟩
      · exact ⟨-y,by change 0< -(f (-y)); rw [map_neg,neg_neg]; exact hgt⟩
    have hstrict := positive_direction_of_strict_weighted_support (-f)
      (fun i => P i-U) (fun i => lam i-α*γ i) B.up_pos
      (B.upper_tilt_identity γ hγ) h hnon hU hv
    change 0< -(f (-w)) at hstrict
    rw [map_neg,hw f hfe,neg_zero,neg_zero] at hstrict
    exact (lt_irrefl _ hstrict)
  · intro h
    obtain ⟨f,hfn,hfe,hfs⟩ := L.lower
    have hnon (i : Fin 3) : 0≤(-f) (P i-D) := by
      change 0 ≤ -(f (P i-D))
      rw [map_sub]
      linarith only [hfs _ (hP i)]
    have hv : ∃ y,0<(-f) y := by
      obtain ⟨y,hy⟩ := hfn
      rcases lt_or_gt_of_ne hy with hlt|hgt
      · exact ⟨y,neg_pos.mpr hlt⟩
      · exact ⟨-y,by change 0< -(f (-y)); rw [map_neg,neg_neg]; exact hgt⟩
    have hstrict := positive_direction_of_strict_weighted_support (-f)
      (fun i => P i-D) (fun i => lam i+β*γ i) B.down_pos
      (B.lower_tilt_identity γ hγ) h hnon hD hv
    change 0< -(f w) at hstrict
    rw [hw f hfe,neg_zero] at hstrict
    exact (lt_irrefl _ hstrict)

end TruthMines.FewDistances.ThreeDistance64
