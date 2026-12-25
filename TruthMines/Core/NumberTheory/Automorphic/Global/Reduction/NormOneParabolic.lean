/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.LocalFactorization
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalQuotient

/-! # The true line parabolic of the norm-one adelic group -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Topology Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K]

/-- Positive idelic module on the actual units of the adele ring. -/
abbrev unitModule (K : Type*) [Field K] [NumberField K] : (Adele K)ˣ→*ℝ :=
  Idele.moduleCharacter.comp Idele.unitsEquiv.symm.toMonoidHom

theorem unitModule_pos (a : (Adele K)ˣ) : 0 < unitModule K a :=
  Idele.moduleCharacter_pos _

theorem continuous_unitModule : Continuous (unitModule K) :=
  Idele.continuous_moduleCharacter.comp Idele.continuous_unitsEquiv_symm

private theorem compact_positiveCharacter_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    (L : Subgroup G) (hL : IsCompact (L:Set G)) (f : G→*ℝ)
    (hf : Continuous f) (hfpos : ∀ g, 0 < f g) (g : G) (hg : g∈L) : f g=1 := by
  obtain ⟨B,hB⟩ := (hL.image hf).bddAbove
  have hle (x : G) (hx : x∈L) : f x ≤ 1 := by
    by_contra h
    obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (lt_of_not_ge h)).eventually_gt_atTop B).exists
    have hb := hB (show f (x^m)∈f '' (L:Set G) from ⟨x^m,L.pow_mem hx m,rfl⟩)
    rw [map_pow] at hb
    exact (not_lt_of_ge hb) hm
  apply le_antisymm (hle g hg)
  calc
    1 = f g * f g⁻¹ := by rw [← map_mul,mul_inv_cancel,map_one]
    _ ≤ f g*1 := mul_le_mul_of_nonneg_left (hle g⁻¹ (L.inv_mem hg)) (hfpos g).le
    _ = _ := mul_one _

theorem determinantModulus_adelicCompactGL {n : ℕ} {g : AdelicGL n K}
    (hg : g∈adelicCompactGL n K) : determinantModulus n K g=1 :=
  compact_positiveCharacter_eq_one _ (isCompact_adelicCompactGL n K) _
    (continuous_determinantModulus n) determinantModulus_pos g hg

/-- The standard adelic compact subgroup inside the determinant-module-one group. -/
def compactNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] : Subgroup (normOneGL n K) :=
  (adelicCompactGL n K).comap (normOneGL n K).subtype

theorem isCompact_compactNormOne (n : ℕ) : IsCompact (compactNormOne n K : Set (normOneGL n K)) :=
  (isClosed_normOneGL (K:=K) n).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_adelicCompactGL n K)

/-- The actual trailing-line parabolic intersected with the determinant-module-one group. -/
def normOneParabolic (n : ℕ) (K : Type*) [Field K] [NumberField K] : Subgroup (normOneGL (n+1) K) :=
  (lineParabolic n (Adele K)).comap (normOneGL (n+1) K).subtype

theorem isClosed_normOneParabolic (n : ℕ) : IsClosed (normOneParabolic n K : Set (normOneGL (n+1) K)) :=
  isClosed_lineParabolic.preimage continuous_subtype_val

theorem normOne_lineParabolic_factorization (n : ℕ) (g : normOneGL (n+1) K) :
    ∃ b : normOneParabolic n K, ∃ k : compactNormOne (n+1) K, g=b.val*k.val := by
  obtain ⟨b,k,hg,hb,hk⟩ := adelic_lineParabolic_factorization n g.val
  have hkn := determinantModulus_adelicCompactGL hk
  have hbn : determinantModulus (n+1) K b=1 := by
    have h := g.property
    change determinantModulus (n+1) K g.val=1 at h
    rw [hg,map_mul,hkn,mul_one] at h
    exact h
  exact ⟨⟨⟨b,hbn⟩,hb⟩,⟨⟨k,hkn⟩,hk⟩,Subtype.ext hg⟩

variable {n : ℕ}

/-- The determinant constraint is implemented by the existing real split
center and the genuine lower-rank determinant-module-one group. -/
def normalizedLevi (h : normOneGL n K) (a : (Adele K)ˣ) : AdelicGL n K :=
  h.val*splitCenter n (- Real.log (unitModule K a))

theorem normalizedLevi_det (hn : 0<n) (h : normOneGL n K) (a : (Adele K)ˣ) :
    determinantModulus n K (normalizedLevi h a) = (unitModule K a)⁻¹ := by
  rw [normalizedLevi,map_mul,show determinantModulus n K h.val=1 from h.property,
    one_mul,determinantModulus_splitCenter hn,Real.exp_neg,Real.exp_log (unitModule_pos a)]

theorem normalizedLevi_mul (h h' : normOneGL n K) (a a' : (Adele K)ˣ) :
    normalizedLevi (h*h') (a*a')=normalizedLevi h a * normalizedLevi h' a' := by
  rw [normalizedLevi,map_mul,Real.log_mul (unitModule_pos a).ne' (unitModule_pos a').ne',
    neg_add,splitCenter_add,normalizedLevi,normalizedLevi]
  change h.val*h'.val*(splitCenter n (- Real.log (unitModule K a))*
      splitCenter n (- Real.log (unitModule K a'))) =
    (h.val*splitCenter n (- Real.log (unitModule K a)))*(h'.val*splitCenter n (- Real.log (unitModule K a')))
  calc
    _ = h.val*(h'.val*splitCenter n (- Real.log (unitModule K a)))*splitCenter n (- Real.log (unitModule K a')) := by group
    _ = h.val*(splitCenter n (- Real.log (unitModule K a))*h'.val)*splitCenter n (- Real.log (unitModule K a')) := by
      rw [splitCenter_central n (- Real.log (unitModule K a)) h'.val]
    _ = _ := by group

def normOneParabolicElement (hn : 0<n) (h : normOneGL n K) (a : (Adele K)ˣ)
    (u : Fin n→Adele K) : normOneParabolic n K :=
  ⟨⟨lineParabolicElement (normalizedLevi h a) a u, by
      change determinantModulus (n+1) K (lineParabolicElement (normalizedLevi h a) a u)=1
      change unitModule K (GeneralLinearGroup.det (lineParabolicElement (normalizedLevi h a) a u))=1
      rw [lineParabolicElement_det,map_mul]
      change determinantModulus n K (normalizedLevi h a)*unitModule K a=1
      rw [normalizedLevi_det hn,inv_mul_cancel₀ (unitModule_pos a).ne']⟩,
    lineParabolicElement_mem _ _ _⟩

theorem normOneParabolicElement_mul (hn : 0<n) (h h' : normOneGL n K)
    (a a' : (Adele K)ˣ) (u u' : Fin n→Adele K) :
    normOneParabolicElement hn h a u * normOneParabolicElement hn h' a' u' =
      normOneParabolicElement hn (h*h') (a*a')
        (u+(↑a⁻¹ : Adele K) • ((normalizedLevi h a).val *ᵥ u')) := by
  apply Subtype.ext
  apply Subtype.ext
  change lineParabolicElement (normalizedLevi h a) a u *
    lineParabolicElement (normalizedLevi h' a') a' u' = _
  rw [lineParabolicElement_mul,← normalizedLevi_mul]
  rfl

/-- These determinant-one-module coordinates are a genuine homeomorphism:
one free idele, a true lower-rank norm-one matrix, and a true additive
adelic unipotent column. -/
def normOneParabolicHomeomorph (hn : 0<n) :
    (normOneGL n K × (Adele K)ˣ × (Fin n→Adele K)) ≃ₜ normOneParabolic n K := by
  let assemble (p : normOneGL n K × (Adele K)ˣ × (Fin n→Adele K)) :=
    normOneParabolicElement hn p.1 p.2.1 p.2.2
  let e := lineParabolicHomeomorph n (Adele K)
  let q (g : normOneParabolic n K) : lineParabolic n (Adele K) :=
    ⟨g.val.val,g.property⟩
  let extract (g : normOneParabolic n K) :
      normOneGL n K × (Adele K)ˣ × (Fin n→Adele K) :=
    (normOneProjection hn (e.symm (q g)).1,(e.symm (q g)).2)
  have hproj (h : normOneGL n K) (a : (Adele K)ˣ) :
      normOneProjection hn (normalizedLevi h a)=h := by
    rw [normalizedLevi,map_mul,normOneProjection_normOne,normOneProjection_splitCenter,mul_one]
  have hq (p : normOneGL n K × (Adele K)ˣ × (Fin n→Adele K)) :
      q (assemble p)=e (normalizedLevi p.1 p.2.1,p.2.1,p.2.2) := rfl
  refine ⟨⟨assemble,extract,?_,?_⟩,?_,?_⟩
  · intro p
    dsimp only [extract]
    rw [hq, e.symm_apply_apply,hproj]
  · intro g
    let p := e.symm (q g)
    have hp : q g=e p := (e.apply_symm_apply _).symm
    have hd : determinantModulus n K p.1 * unitModule K p.2.1=1 := by
      have hg := g.val.property
      change determinantModulus (n+1) K (q g).val=1 at hg
      rw [hp] at hg
      change unitModule K (GeneralLinearGroup.det (lineParabolicElement p.1 p.2.1 p.2.2))=1 at hg
      rw [lineParabolicElement_det,map_mul] at hg
      exact hg
    have hdet : determinantModulus n K p.1=(unitModule K p.2.1)⁻¹ := by
      calc
        _ = (determinantModulus n K p.1*unitModule K p.2.1)*(unitModule K p.2.1)⁻¹ := by
          rw [mul_assoc,mul_inv_cancel₀ (unitModule_pos p.2.1).ne',mul_one]
        _ = _ := by rw [hd,one_mul]
    have he : normalizedLevi (normOneProjection hn p.1) p.2.1=p.1 := by
      change p.1*(splitCenter n (Real.log (determinantModulus n K p.1)))⁻¹*
        splitCenter n (- Real.log (unitModule K p.2.1))=p.1
      rw [hdet,Real.log_inv,inv_mul_cancel_right]
    apply Subtype.ext
    apply Subtype.ext
    change lineParabolicElement (normalizedLevi (normOneProjection hn p.1) p.2.1) p.2.1 p.2.2=g.val.val
    rw [he]
    exact congrArg Subtype.val hp.symm
  · have ha : Continuous (fun p : normOneGL n K × (Adele K)ˣ × (Fin n→Adele K) =>
        Real.log (unitModule K p.2.1)) :=
      (continuous_unitModule.comp (continuous_fst.comp continuous_snd)).log
        (fun p => (unitModule_pos p.2.1).ne')
    have hA : Continuous (fun p : normOneGL n K × (Adele K)ˣ × (Fin n→Adele K) =>
        normalizedLevi p.1 p.2.1) :=
      (continuous_subtype_val.comp continuous_fst).mul ((continuous_splitCenter n).comp ha.neg)
    exact ((continuous_lineParabolicElement.comp (hA.prodMk continuous_snd)).subtype_mk _).subtype_mk _
  · have hq : Continuous q := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hc := e.symm.continuous.comp hq
    exact ((continuous_normOneProjection hn).comp (continuous_fst.comp hc)).prodMk (continuous_snd.comp hc)

@[simp] theorem normOneParabolicHomeomorph_apply (hn : 0<n)
    (p : normOneGL n K × (Adele K)ˣ × (Fin n→Adele K)) :
    normOneParabolicHomeomorph hn p=normOneParabolicElement hn p.1 p.2.1 p.2.2 := rfl

/-- The preceding unit coordinate is equivalently the existing idele
group, with its restricted product topology and Borel Haar theory. -/
def normOneParabolicIdeleHomeomorph (hn : 0<n) :
    (normOneGL n K × Idele K × (Fin n→Adele K)) ≃ₜ normOneParabolic n K :=
  ((Homeomorph.refl _).prodCongr
    ((⟨Idele.unitsEquiv.toEquiv,Idele.continuous_unitsEquiv,Idele.continuous_unitsEquiv_symm⟩ :
      Idele K ≃ₜ (Adele K)ˣ).prodCongr (Homeomorph.refl _))).trans (normOneParabolicHomeomorph hn)

@[simp] theorem normOneParabolicIdeleHomeomorph_apply (hn : 0<n)
    (p : normOneGL n K × Idele K × (Fin n→Adele K)) :
    normOneParabolicIdeleHomeomorph hn p =
      normOneParabolicElement hn p.1 (Idele.unitsEquiv p.2.1) p.2.2 := rfl

/-- The unit on the trailing diagonal of the genuine line parabolic. -/
abbrev parabolicLineUnit (hn : 0<n) (p : normOneParabolic n K) : (Adele K)ˣ :=
  ((normOneParabolicHomeomorph hn).symm p).2.1

@[simp] theorem parabolicLineUnit_val (hn : 0<n) (p : normOneParabolic n K) :
    (parabolicLineUnit hn p).val = p.val.val.val (Fin.last n) (Fin.last n) := by
  obtain ⟨q,rfl⟩ := (normOneParabolicHomeomorph hn).surjective p
  rw [parabolicLineUnit,(normOneParabolicHomeomorph hn).symm_apply_apply,normOneParabolicHomeomorph_apply]
  change q.2.1.val=(lineParabolicElement (normalizedLevi q.1 q.2.1) q.2.1 q.2.2).val (Fin.last n) (Fin.last n)
  simp

/-- The line character on the actual determinant-module-one parabolic. -/
def parabolicLineModule (hn : 0<n) : normOneParabolic n K→*ℝ where
  toFun g := unitModule K ((normOneParabolicHomeomorph hn).symm g).2.1
  map_one' := by
    have he : normOneParabolicHomeomorph (K:=K) hn (1,1,0)=1 := by
      apply Subtype.ext
      apply Subtype.ext
      change lineParabolicElement (normalizedLevi 1 1) 1 0=1
      simp [normalizedLevi]
    rw [← he,(normOneParabolicHomeomorph hn).symm_apply_apply]
    exact map_one _
  map_mul' g h := by
    obtain ⟨p,rfl⟩ := (normOneParabolicHomeomorph hn).surjective g
    obtain ⟨q,rfl⟩ := (normOneParabolicHomeomorph hn).surjective h
    rw [(normOneParabolicHomeomorph hn).symm_apply_apply,(normOneParabolicHomeomorph hn).symm_apply_apply]
    change unitModule K ((normOneParabolicHomeomorph hn).symm
      (normOneParabolicHomeomorph hn p * normOneParabolicHomeomorph hn q)).2.1 =
      unitModule K p.2.1 * unitModule K q.2.1
    rw [normOneParabolicHomeomorph_apply,normOneParabolicHomeomorph_apply,normOneParabolicElement_mul]
    change unitModule K ((normOneParabolicHomeomorph hn).symm (normOneParabolicHomeomorph hn
      (p.1*q.1,p.2.1*q.2.1,p.2.2+(↑p.2.1⁻¹:Adele K) • ((normalizedLevi p.1 p.2.1).val*ᵥ q.2.2)))).2.1=_
    rw [(normOneParabolicHomeomorph hn).symm_apply_apply,map_mul]

theorem continuous_parabolicLineModule (hn : 0<n) : Continuous (parabolicLineModule (K:=K) hn) :=
  continuous_unitModule.comp (continuous_fst.comp (continuous_snd.comp (normOneParabolicHomeomorph hn).symm.continuous))

theorem parabolicLineModule_pos (hn : 0<n) (p : normOneParabolic n K) : 0<parabolicLineModule hn p :=
  unitModule_pos _

/-- The line modulus is one on the compact intersection: the actual
parabolic truncation is therefore independent of compact-factor choices. -/
theorem parabolicLineModule_eq_one_of_compact (hn : 0<n)
    (p : normOneParabolic n K) (hp : p.val∈compactNormOne (n+1) K) :
    parabolicLineModule hn p=1 := by
  let C := (compactNormOne (n+1) K).comap (normOneParabolic n K).subtype
  have hC : IsCompact (C:Set (normOneParabolic n K)) :=
    (isClosed_normOneParabolic (K:=K) n).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_compactNormOne (n+1))
  exact compact_positiveCharacter_eq_one C hC (parabolicLineModule hn)
    (continuous_parabolicLineModule hn) (parabolicLineModule_pos hn) p hp

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
