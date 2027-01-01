/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-! # A common standard affine for a finite family of projective points

Any finite set of points of the projective spectrum of a nonnegatively
graded ring fits in a single standard affine. The construction does not
assume a field, an infinite residue field, or equal residue characteristics.
The standard affine can be required to lie in a prescribed open; its inverse
image under a locally closed immersion can therefore also be made affine.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v
/-- A simultaneous algebraic avoidance device: the exponent is chosen only
for the finite family in question. The open defined by this form need not
equal the union of the two input opens on other points. -/
private theorem simultaneous_binary_avoid {ι : Type v} [Fintype ι] (R : ι → Type u)
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)] (a b : ∀ i, R i) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, a i ≠ 0 ∨ b i ≠ 0 →
      (a i ^ m)^2 - a i ^ m * b i ^ m + (b i ^ m)^2 ≠ 0 := by
  classical
  let P (i : ι) := ∃ n : ℕ, 0 < n ∧ a i ^ n = b i ^ n
  let d (i : ι) := if h : P i then h.choose else 1
  have hd (i : ι) : 0 < d i := by
    dsimp only [d]
    split
    next h => exact h.choose_spec.1
    next => exact Nat.one_pos
  let m := ∏ i, d i
  have hm : 0 < m := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne')
  refine ⟨m,hm,?_⟩
  intro i hne hz
  have h3 : (a i ^ m)^3 = -(b i ^ m)^3 := by
    linear_combination (a i ^ m + b i ^ m) * hz
  have h6 : (a i ^ m)^6 = (b i ^ m)^6 := by
    calc
      _ = ((a i ^ m)^3)^2 := by ring
      _ = _ := by rw [h3]; ring
  have hp : P i := ⟨m*6,by omega,by simpa only [pow_mul] using h6⟩
  have hdi : a i ^ d i = b i ^ d i := by simpa only [d,dite_eq_left hp] using hp.choose_spec.2
  obtain ⟨r,hr⟩ := (show d i ∣ m from Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have he : a i ^ m = b i ^ m := by rw [hr,pow_mul,pow_mul,hdi]
  rw [he,← sq,sub_self,zero_add] at hz
  have hb : b i = 0 := by
    by_contra hn
    exact (pow_ne_zero 2 (pow_ne_zero m hn)) hz
  rcases hne with ha | hb'
  · exact pow_ne_zero m ha (by rw [he,hb,zero_pow hm.ne'])
  · exact hb' hb

variable {σ : Type v} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

set_option backward.isDefEq.respectTransparency false in
private theorem positive_basic_at (x : Proj 𝒜) :
    ∃ (a : A) (d : ℕ), a ∈ 𝒜 d ∧ 0 < d ∧ x ∈ Proj.basicOpen 𝒜 a := by
  let C := Proj.affineOpenCover 𝒜
  let i : Σ n : PNat, 𝒜 n := C.idx x
  refine ⟨i.2,i.1,i.2.2,i.1.2,?_⟩
  have hx := C.covers x
  change x ∈ (Proj.awayι 𝒜 (i.2 : A) i.2.2 i.1.2).opensRange at hx
  rwa [Proj.opensRange_awayι] at hx

private theorem merge_standard_affines (S : Finset (Proj 𝒜)) {a b : A} {d e : ℕ}
    (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 e) (hd : 0 < d) (he : 0 < e)
    (cover : ∀ x ∈ S, x ∈ Proj.basicOpen 𝒜 a ∨ x ∈ Proj.basicOpen 𝒜 b) :
    ∃ (c : A) (n : ℕ), c ∈ 𝒜 n ∧ 0 < n ∧ (∀ x ∈ S, x ∈ Proj.basicOpen 𝒜 c) ∧
      Proj.basicOpen 𝒜 c ≤ Proj.basicOpen 𝒜 a ⊔ Proj.basicOpen 𝒜 b := by
  classical
  let u := a^e
  let v := b^d
  let D := e*d
  have hu : u ∈ 𝒜 D := by simpa [u,D,nsmul_eq_mul] using SetLike.pow_mem_graded e ha
  have hv : v ∈ 𝒜 D := by simpa [v,D,nsmul_eq_mul,Nat.mul_comm] using SetLike.pow_mem_graded d hb
  let I (i : S) : Ideal A := i.val.asHomogeneousIdeal.toIdeal
  let R (i : S) := A ⧸ I i
  have inst (i : S) : (I i).IsPrime := i.val.isPrime
  let φ (i : S) := Ideal.Quotient.mk (I i)
  obtain ⟨m,hm,avoid⟩ := simultaneous_binary_avoid R (fun i ↦ φ i u) (fun i ↦ φ i v)
  let U := u^m
  let V := v^m
  let N := m*D
  have hU : U ∈ 𝒜 N := by simpa [U,N,nsmul_eq_mul] using SetLike.pow_mem_graded m hu
  have hV : V ∈ 𝒜 N := by simpa [V,N,nsmul_eq_mul] using SetLike.pow_mem_graded m hv
  refine ⟨U^2-U*V+V^2,N+N,add_mem (sub_mem ?_ (SetLike.mul_mem_graded hU hV)) ?_,by dsimp [N,D]; positivity,?_,?_⟩
  · rw [sq]; exact SetLike.mul_mem_graded hU hU
  · rw [sq]; exact SetLike.mul_mem_graded hV hV
  · intro x hx
    let i : S := ⟨x,hx⟩
    have hne : φ i u ≠ 0 ∨ φ i v ≠ 0 := by
      rcases cover x hx with h | h
      · left; change Ideal.Quotient.mk (I i) (a^e) ≠ 0
        rw [map_pow]; exact pow_ne_zero _ (fun hh ↦ h ((Ideal.Quotient.eq_zero_iff_mem).mp hh))
      · right; change Ideal.Quotient.mk (I i) (b^d) ≠ 0
        rw [map_pow]; exact pow_ne_zero _ (fun hh ↦ h ((Ideal.Quotient.eq_zero_iff_mem).mp hh))
    intro h
    have eq0 : φ i (U^2-U*V+V^2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    exact avoid i hne (by simpa only [map_add,map_sub,map_pow,map_mul,U,V] using eq0)

  · intro x hx
    by_cases h₁ : x ∈ Proj.basicOpen 𝒜 a
    · exact Or.inl h₁
    by_cases h₂ : x ∈ Proj.basicOpen 𝒜 b
    · exact Or.inr h₂
    exfalso
    apply hx
    let P := x.asHomogeneousIdeal.toIdeal
    have h₁' : a ∈ P := Classical.not_not.mp h₁
    have h₂' : b ∈ P := Classical.not_not.mp h₂
    have hU' : U ∈ P := P.pow_mem_of_mem (P.pow_mem_of_mem h₁' e he) m hm
    have hV' : V ∈ P := P.pow_mem_of_mem (P.pow_mem_of_mem h₂' d hd) m hm
    exact P.add_mem (P.sub_mem (P.pow_mem_of_mem hU' 2 (by decide)) (P.mul_mem_left _ hV'))
      (P.pow_mem_of_mem hV' 2 (by decide))

private theorem positive_basic_at_within (U : (Proj 𝒜).Opens) (x : Proj 𝒜) (hx : x ∈ U) :
    ∃ (a : A) (d : ℕ), a ∈ 𝒜 d ∧ 0 < d ∧ x ∈ Proj.basicOpen 𝒜 a ∧ Proj.basicOpen 𝒜 a ≤ U := by
  obtain ⟨_,⟨_,⟨f,rfl⟩,rfl⟩,hxf,hfU⟩ := (Proj.isBasis_basicOpen 𝒜).exists_subset_of_mem_open hx U.isOpen
  have hv : x ∈ Proj.basicOpen 𝒜 f := hxf
  rw [Proj.basicOpen_eq_iSup_proj] at hv
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hv
  let c := GradedRing.proj 𝒜 i f
  have hc : c ∈ 𝒜 i := (DirectSum.decompose 𝒜 f i).property
  have hle : Proj.basicOpen 𝒜 c ≤ Proj.basicOpen 𝒜 f := by
    rw [Proj.basicOpen_eq_iSup_proj 𝒜 f]; exact le_iSup (fun n : ℕ ↦ Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 n f)) i
  obtain ⟨b,e,hb,he,hxb⟩ := positive_basic_at 𝒜 x
  refine ⟨c*b,i+e,SetLike.mul_mem_graded hc hb,by omega,?_,?_⟩
  · rw [Proj.basicOpen_mul]; exact ⟨hi,hxb⟩
  · rw [Proj.basicOpen_mul]; exact inf_le_left.trans (hle.trans hfU)

/-- Every finite set inside a prescribed open of Proj has a single
standard affine neighbourhood still inside that open. -/
theorem exists_standardAffine_finset_within (U : (Proj 𝒜).Opens) (S : Finset (Proj 𝒜))
    (h : ∀ x ∈ S, x ∈ U) : ∃ (a : A) (d : ℕ), a ∈ 𝒜 d ∧ 0 < d ∧
      IsAffineOpen (Proj.basicOpen 𝒜 a) ∧ (∀ x ∈ S, x ∈ Proj.basicOpen 𝒜 a) ∧ Proj.basicOpen 𝒜 a ≤ U := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,1,zero_mem _,Nat.one_pos,Proj.isAffineOpen_basicOpen 𝒜 _ (zero_mem _) Nat.one_pos,by simp,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a,d,ha,hd,_,hS,haU⟩ := ih (fun y hy ↦ h y (Finset.mem_insert_of_mem hy))
    obtain ⟨b,e,hb,he,hx',hbU⟩ := positive_basic_at_within 𝒜 U x (h x (Finset.mem_insert_self ..))
    obtain ⟨c,n,hc,hn,hall,hle⟩ := merge_standard_affines 𝒜 (insert x S) ha hb hd he (fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inr hx'
      · exact Or.inl (hS y hy))
    exact ⟨c,n,hc,hn,Proj.isAffineOpen_basicOpen 𝒜 _ hc hn,hall,hle.trans (sup_le haU hbU)⟩

/-- Every finite set in a projective spectrum is contained in a single
standard affine of positive degree, including over finite fields. -/
theorem exists_standardAffine_finset (S : Finset (Proj 𝒜)) :
    ∃ (a : A) (d : ℕ), a ∈ 𝒜 d ∧ 0 < d ∧
      IsAffineOpen (Proj.basicOpen 𝒜 a) ∧ ∀ x ∈ S, x ∈ Proj.basicOpen 𝒜 a := by
  obtain ⟨a,d,ha,hd,hU,hS,_⟩ := exists_standardAffine_finset_within 𝒜 ⊤ S (by simp)
  exact ⟨a,d,ha,hd,hU,hS⟩

/-- On a closed subscheme the inverse image of the same ambient standard
affine is affine and contains the original finite set. -/
theorem exists_affinePreimage_finset_projective {X : Scheme.{u}} (j : X ⟶ Proj 𝒜)
    [IsAffineHom j] (S : Finset X) : ∃ (a : A) (d : ℕ), a ∈ 𝒜 d ∧ 0 < d ∧
      IsAffineOpen (j ⁻¹ᵁ Proj.basicOpen 𝒜 a) ∧ ∀ x ∈ S, x ∈ j ⁻¹ᵁ Proj.basicOpen 𝒜 a := by
  classical
  obtain ⟨a,d,ha,hd,hU,hS⟩ := exists_standardAffine_finset 𝒜 (S.image j)
  exact ⟨a,d,ha,hd,hU.preimage j,fun x hx ↦ hS (j x) (Finset.mem_image_of_mem j hx)⟩

/-- A locally closed subscheme of a projective spectrum has the common
affine neighbourhood property. In particular the immersion need not be
affine and the scheme need not be projective or proper. -/
theorem exists_affinePreimage_finset_of_immersion {X : Scheme.{u}} (j : X ⟶ Proj 𝒜)
    [IsImmersion j] (S : Finset X) : ∃ (a : A) (d : ℕ), a ∈ 𝒜 d ∧ 0 < d ∧
      IsAffineOpen (j ⁻¹ᵁ Proj.basicOpen 𝒜 a) ∧ ∀ x ∈ S, x ∈ j ⁻¹ᵁ Proj.basicOpen 𝒜 a := by
  classical
  let V := j.coborderRange
  have hS : ∀ x ∈ S.image j, x ∈ V := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact subset_coborder (Set.mem_range_self z)
  obtain ⟨a,d,ha,hd,hU,ht,hle⟩ := exists_standardAffine_finset_within 𝒜 V (S.image j) hS
  have hR : Proj.basicOpen 𝒜 a ≤ V.ι.opensRange := by rwa [Scheme.Opens.opensRange_ι]
  have hh := (hU.preimage_of_isOpenImmersion V.ι hR).preimage j.liftCoborder
  refine ⟨a,d,ha,hd,?_,fun x hx ↦ ht (j x) (Finset.mem_image_of_mem j hx)⟩
  rwa [← j.liftCoborder_ι]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
