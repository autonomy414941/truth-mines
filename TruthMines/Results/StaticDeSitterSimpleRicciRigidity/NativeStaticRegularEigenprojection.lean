/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticWeylLowerSpectrum
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineGerm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Actual smooth spectral projections and normalization on the regular loci -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology Matrix
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

def otherIndex₁ (i : Fin 3) : Fin 3 := i+1
def otherIndex₂ (i : Fin 3) : Fin 3 := i+2

private theorem other_indices (i : Fin 3) :
    i ≠ otherIndex₁ i ∧ i ≠ otherIndex₂ i ∧
      ∀ j : Fin 3, j ≠ i → j=otherIndex₁ i ∨ j=otherIndex₂ i := by
  fin_cases i <;> decide

def staticWeylStrictProjection (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (i : Fin 3) :
    TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p :=
  let l := staticWeylValues S hgap p
  let W := staticWeylSharp S p
  ((l i-l (otherIndex₁ i))*(l i-l (otherIndex₂ i)))⁻¹ •
    ((W-l (otherIndex₁ i) • 1)*(W-l (otherIndex₂ i) • 1))

theorem staticWeylStrict_values_injective (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M} (hp : p∈staticWeylStrictSet S hgap) :
    Function.Injective (staticWeylValues S hgap p) := by
  obtain ⟨E,_,hba,hcb,_,hD,_,_,_⟩ := staticWeylValues_eigenbasis S hgap p
  have hcb' : staticWeylValues S hgap p 2 < staticWeylValues S hgap p 1 := by
    rcases eq_or_lt_of_le hcb with h | h
    · change 0 < staticWeylDiscriminant S hgap p at hp
      rw [hD, h,sub_self,zero_pow (by decide : (2:ℕ)≠0)] at hp
      exact (lt_irrefl 0 hp).elim
    · exact h
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · change staticWeylValues S hgap p 0 = staticWeylValues S hgap p 1 at h
    exfalso; linarith
  · change staticWeylValues S hgap p 0 = staticWeylValues S hgap p 2 at h
    exfalso; linarith
  · change staticWeylValues S hgap p 1 = staticWeylValues S hgap p 0 at h
    exfalso; linarith
  · rfl
  · change staticWeylValues S hgap p 1 = staticWeylValues S hgap p 2 at h
    exfalso; linarith
  · change staticWeylValues S hgap p 2 = staticWeylValues S hgap p 0 at h
    exfalso; linarith
  · change staticWeylValues S hgap p 2 = staticWeylValues S hgap p 1 at h
    exfalso; linarith
  · rfl

theorem staticWeylStrictProjection_basis (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M} (hp : p∈staticWeylStrictSet S hgap)
    (E : Module.Basis (Fin 3) ℝ (TangentSpace I3 p))
    (hE : ∀ j, staticWeylSharp S p (E j)=staticWeylValues S hgap p j • E j)
    (i j : Fin 3) :
    staticWeylStrictProjection S hgap p i (E j)=if j=i then E j else 0 := by
  let l := staticWeylValues S hgap p
  let W := staticWeylSharp S p
  let b := l (otherIndex₁ i)
  let c := l (otherIndex₂ i)
  have hd : (l i-b)*(l i-c) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr ((staticWeylStrict_values_injective S hgap hp).ne (other_indices i).1))
      (sub_ne_zero.mpr ((staticWeylStrict_values_injective S hgap hp).ne (other_indices i).2.1))
  have h₁ (k : ℝ) : (W-k • 1) (E j)=(l j-k) • E j := by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,hE,sub_smul,W,l]
  change (((l i-b)*(l i-c))⁻¹ • ((W-b • 1)*(W-c • 1)) :
    TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p) (E j) = _
  rw [LinearMap.smul_apply,Module.End.mul_apply,h₁ c,map_smul,h₁ b,smul_smul,smul_smul]
  by_cases h : j=i
  · subst j
    simp only [ite_true]
    rw [mul_assoc,show ((l i-b)*(l i-c))⁻¹*((l i-c)*(l i-b)) = 1 by
       rw [mul_comm (l i-c) (l i-b),inv_mul_cancel₀ hd],one_smul]
  · simp only [h,ite_false]
    rcases (other_indices i).2.2 j h with h | h
    · rw [h]
      change (((l i-b)*(l i-c))⁻¹*(b-c)*(b-b)) • E _ = 0
      simp
    · rw [h]
      change (((l i-b)*(l i-c))⁻¹*(c-c)*(c-b)) • E _ = 0
      simp

theorem staticWeylStrictProjection_image_eigen (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M} (hp : p∈staticWeylStrictSet S hgap)
    (i : Fin 3) (u : TangentSpace I3 p) :
    staticWeylSharp S p (staticWeylStrictProjection S hgap p i u) =
      staticWeylValues S hgap p i • staticWeylStrictProjection S hgap p i u := by
  obtain ⟨E,_,_,_,_,_,_,_,hE⟩ := staticWeylValues_eigenbasis S hgap p
  rw [← E.sum_repr u]
  simp only [map_sum,map_smul,Finset.smul_sum,staticWeylStrictProjection_basis S hgap hp E hE]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=i
  · subst j
    simp only [ite_true]
    rw [hE,smul_comm]
  · simp [h]

theorem staticWeylStrictProjection_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M} (hp : p∈staticWeylStrictSet S hgap)
    (i : Fin 3) (X : Fld) (hX : ContMDiffAt I3 I3.tangent ∞ (T% X) p) :
    ContMDiffAt I3 I3.tangent ∞ (T% (fun q => staticWeylStrictProjection S hgap q i (X q))) p := by
  let a (q : M) := staticWeylValues S hgap q i
  let b (q : M) := staticWeylValues S hgap q (otherIndex₁ i)
  let c (q : M) := staticWeylValues S hgap q (otherIndex₂ i)
  let W : Fld → Fld := fun Y q => staticWeylSharp S q (Y q)
  have ha := staticWeylValues_smoothAt_strict S hgap hp i
  have hb := staticWeylValues_smoothAt_strict S hgap hp (otherIndex₁ i)
  have hc := staticWeylValues_smoothAt_strict S hgap hp (otherIndex₂ i)
  have hd : (a p-b p)*(a p-c p) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr ((staticWeylStrict_values_injective S hgap hp).ne (other_indices i).1))
      (sub_ne_zero.mpr ((staticWeylStrict_values_injective S hgap hp).ne (other_indices i).2.1))
  have hinv : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => ((a q-b q)*(a q-c q))⁻¹) p :=
    ((ha.sub hb).mul (ha.sub hc)).inv₀ hd
  let Y : Fld := W X - c • X
  have hY : ContMDiffAt I3 I3.tangent ∞ (T% Y) p :=
    (staticWeylSharp_smoothAt S X p hX).sub_section (hc.smul_section hX)
  have hZ := (staticWeylSharp_smoothAt S Y p hY).sub_section (hb.smul_section hY)
  exact hinv.smul_section hZ


theorem staticWeylProjector_basis_of_values (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M)
    (E : Module.Basis (Fin 3) ℝ (TangentSpace I3 p))
    (hg : ∀ i j, S.g.form p (E i) (E j)=if i=j then 1 else 0)
    (hE : ∀ j, staticWeylSharp S p (E j)=staticWeylValues S hgap p j • E j)
    (i : Fin 3) : staticWeylProjector S hgap p (E i)=if i=0 then E i else 0 := by
  have hn : S.g.form p (E 0) (E 0)=1 := by rw [hg]; simp
  have he := (staticWeylSharp_eigen_iff S p (E 0) _).1 (hE 0)
  rw [staticWeylProjector_orthogonal_formula S hgap p (E 0) (E i) hn he,hg]
  by_cases h : i=0
  · subst i
    simp
  · simp [h]

theorem staticWeyl_complement_eigen (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M}
    (hp : staticWeylDiscriminant S hgap p=0) (u : TangentSpace I3 p) :
    staticWeylSharp S p (u-staticWeylProjector S hgap p u) =
      staticWeylValues S hgap p 1 • (u-staticWeylProjector S hgap p u) := by
  obtain ⟨E,_,_,_,_,hD,_,hg,hE⟩ := staticWeylValues_eigenbasis S hgap p
  have h12 : staticWeylValues S hgap p 1 = staticWeylValues S hgap p 2 := by
    rw [hp] at hD
    nlinarith [sq_nonneg (staticWeylValues S hgap p 1-staticWeylValues S hgap p 2)]
  let Q : TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p := 1-staticWeylProjector S hgap p
  have hQ (i : Fin 3) : Q (E i)=if i=0 then 0 else E i := by
    change E i-staticWeylProjector S hgap p (E i)=_
    rw [staticWeylProjector_basis_of_values S hgap p E hg hE]
    split_ifs <;> simp
  change staticWeylSharp S p (Q u)=staticWeylValues S hgap p 1 • Q u
  rw [← E.sum_repr u]
  simp only [map_sum,map_smul,Finset.smul_sum,hQ]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i
  · change (E.repr u 0) • staticWeylSharp S p 0 = staticWeylValues S hgap p 1 •
      ((E.repr u 0) • (0 : TangentSpace I3 p))
    simp
  · change (E.repr u 1) • staticWeylSharp S p (E 1) =
      staticWeylValues S hgap p 1 • ((E.repr u 1) • E 1)
    rw [hE,smul_comm]
  · change (E.repr u 2) • staticWeylSharp S p (E 2) =
      staticWeylValues S hgap p 1 • ((E.repr u 2) • E 2)
    rw [hE,← h12,smul_comm]

theorem staticWeyl_distinct_eigen_orthogonal (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (u v : TangentSpace I3 p) (a b : ℝ)
    (hu : staticWeylSharp S p u=a • u) (hv : staticWeylSharp S p v=b • v)
    (hab : a ≠ b) : S.g.form p u v=0 := by
  have h := (staticWeylSharp_pair S p u v).trans
    ((staticWeyl3_symmetric S p u v).trans (staticWeylSharp_pair S p v u).symm)
  rw [hu,hv] at h
  simp only [map_smul,smul_apply,smul_eq_mul,S.g.symmetric p v u] at h
  exact (mul_eq_zero.mp (show (a-b)*S.g.form p u v=0 by linarith)).resolve_left (sub_ne_zero.mpr hab)

/-- Pointwise normalization of a genuine section in the native metric. -/
def staticNormalizeSection (S : CompactOrientedStaticDeSitterTriple M) (X : Fld) : Fld :=
  fun p => (Real.sqrt (S.g.form p (X p) (X p)))⁻¹ • X p

theorem staticNormalizeSection_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    (X : Fld) (p : M) (hX : ContMDiffAt I3 I3.tangent ∞ (T% X) p)
    (hp : 0 < S.g.form p (X p) (X p)) :
    ContMDiffAt I3 I3.tangent ∞ (T% (staticNormalizeSection S X)) p := by
  have hs := (Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp p
    (staticMetric_pair_smoothAt S X X p hX hX)
  exact (hs.inv₀ (Real.sqrt_pos.mpr hp).ne').smul_section hX

theorem staticNormalizeSection_unit (S : CompactOrientedStaticDeSitterTriple M)
    (X : Fld) (p : M) (hp : 0 < S.g.form p (X p) (X p)) :
    S.g.form p (staticNormalizeSection S X p) (staticNormalizeSection S X p)=1 := by
  let N := S.g.form p (X p) (X p)
  have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  change S.g.form p ((Real.sqrt N)⁻¹ • X p) ((Real.sqrt N)⁻¹ • X p)=1
  simp only [map_smul,smul_apply,smul_eq_mul]
  change (Real.sqrt N)⁻¹*((Real.sqrt N)⁻¹*N)=1
  field_simp
  exact (Real.sq_sqrt hp.le).symm

theorem staticNormalizeSection_of_unit (S : CompactOrientedStaticDeSitterTriple M)
    (X : Fld) (p : M) (hp : S.g.form p (X p) (X p)=1) :
    staticNormalizeSection S X p=X p := by
  simp [staticNormalizeSection,hp]

theorem staticNormalizeSection_eigen (S : CompactOrientedStaticDeSitterTriple M)
    (X : Fld) (p : M) (a : ℝ) (hX : staticWeylSharp S p (X p)=a • X p) :
    staticWeylSharp S p (staticNormalizeSection S X p)=a • staticNormalizeSection S X p := by
  unfold staticNormalizeSection
  rw [map_smul,hX,smul_comm]

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
