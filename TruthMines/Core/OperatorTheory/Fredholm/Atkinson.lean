/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Atkinson's theorem for Banach spaces

A bounded linear operator between real or complex Banach spaces is Fredholm
if and only if it has a bounded parametrix modulo compact operators.
Different left and right parametrices suffice. Compact perturbations
preserve Fredholmness and index.

See F. V. Atkinson, *The normal solubility of linear equations in normed
spaces*, Mat. Sb. 28 (1951), 3--14; S. Haller, *The Atiyah--Singer index
theorem*, lecture notes, Thm. I.3.1, Lem. I.3.2 and Cor. I.3.3.
We use the compactness of the quotient of a neighbourhood for the cokernel
argument, so no approximation-property or Hilbert-space hypothesis is needed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Function Set Submodule Topology
open scoped NNReal LinearMap.FiniteRangeSetoid

namespace TruthMines.Core.OperatorTheory.Fredholm

open ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem strict_of_closed_range [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (hr : IsClosed (T.range : Set F)) : IsStrictMap T := by
  let : CompleteSpace T.range := hr.completeSpace_coe
  have hq : IsQuotientMap T.rangeRestrict :=
    T.rangeRestrict.isQuotientMap T.toLinearMap.surjective_rangeRestrict
  have he : (T : E → F) = Subtype.val ∘ T.rangeRestrict := rfl
  rw [he]
  exact IsEmbedding.subtypeVal.isStrictMap_iff.1 hq.isStrictMap

/-- A finite-dimensional kernel and closed finite-codimensional range give
Mathlib Fredholmness for Banach spaces. -/
theorem isFredholm_of_finite_ker_coker [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (hk : FiniteDimensional 𝕜 T.ker)
    (hr : IsClosed (T.range : Set F)) (hc : T.range.CoFG) : T.IsFredholm := by
  let : FiniteDimensional 𝕜 T.ker := hk
  exact ⟨strict_of_closed_range T hr, hr, hk, hc,
    Submodule.ClosedComplemented.of_finiteDimensional T.ker⟩

/-- A continuous linear map with finite-dimensional range is compact. -/
theorem isCompactOperator_of_hasFiniteRange (T : E →L[𝕜] F)
    (hT : T.toLinearMap.HasFiniteRange) : IsCompactOperator T := by
  let : FiniteDimensional 𝕜 T.range :=
    (fg_iff_finiteDimensional _).1 hT.fg_range
  let : LocallyCompactSpace 𝕜 :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℝ 𝕜
  let : LocallyCompactSpace T.range :=
    LocallyCompactSpace.of_finiteDimensional_of_complete 𝕜 T.range
  exact (isCompactOperator_of_locallyCompactSpace_dom T.rangeRestrict).clm_comp
    T.range.subtypeL

section IdSub

variable (K : E →L[𝕜] E) (hK : IsCompactOperator K)
include hK

private theorem finite_ker_id_sub :
    FiniteDimensional 𝕜 (ContinuousLinearMap.id 𝕜 E - K).ker := by
  let L := ContinuousLinearMap.id 𝕜 E - K
  have hfix (x : E) (hx : x ∈ L.ker) : K x = x := by
    have he : x - K x = 0 := hx
    exact (sub_eq_zero.mp he).symm
  have hpres (x : E) (hx : x ∈ L.ker) : K x ∈ L.ker := by
    rw [hfix x hx]
    exact hx
  have h := (show IsCompactOperator K.toLinearMap from hK).restrict hpres L.isClosed_ker
  have he : (K.toLinearMap.restrict hpres : L.ker → L.ker) = _root_.id := by
    funext x
    exact Subtype.ext (hfix x.val x.property)
  rw [he] at h
  exact FiniteDimensional.of_isCompactOperator_id h

private theorem antilipschitz_on_complement
    (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hdis : Disjoint M (ContinuousLinearMap.id 𝕜 E - K).ker) :
    ∃ C, AntilipschitzWith C ((ContinuousLinearMap.id 𝕜 E - K).domRestrict M) := by
  let L := ContinuousLinearMap.id 𝕜 E - K
  let T := L.domRestrict M
  change ∃ C, AntilipschitzWith C T
  rw [antilipschitzWith_iff_exists_mul_le_norm]
  by_contra! hn
  obtain ⟨ε,_,hε,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex (n : ℕ) : ∃ x : M, ‖x‖ = 1 ∧ ‖T x‖ < ε n := by
    obtain ⟨u,hu⟩ := hn (ε n) (hε n)
    have hp : 0 < ‖u‖ := by
      by_contra! hh
      have he : u = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
      simp [he] at hu
    let c : 𝕜 := (‖u‖⁻¹ : ℝ)
    have hc : ‖c‖ = ‖u‖⁻¹ := RCLike.norm_of_nonneg (inv_nonneg.mpr hp.le)
    refine ⟨c • u, by rw [norm_smul,hc,inv_mul_cancel₀ hp.ne'], ?_⟩
    rw [map_smul,norm_smul,hc,← div_eq_inv_mul]
    exact (div_lt_iff₀ hp).2 (by simpa only [mul_comm] using hu)
  choose x hx hTx using hex
  have hTlim : Tendsto (fun n => T (x n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hTx n).le) hlim
  obtain ⟨C,hC,hCK⟩ := hK.image_closedBall_subset_compact 1
  have hmemb (n : ℕ) : K (x n : E) ∈ C := hCK
    ⟨(x n : E), by simp only [Metric.mem_closedBall,dist_zero_right]; exact (hx n).le, rfl⟩
  obtain ⟨y,_,φ,hφ,hy⟩ := hC.tendsto_subseq hmemb
  have hsub : Tendsto (fun n => T (x (φ n))) atTop (𝓝 0) :=
    hTlim.comp hφ.tendsto_atTop
  have hsum : Tendsto (fun n => (x (φ n) : E)) atTop (𝓝 y) := by
    have ht := hy.add hsub
    have he (n : ℕ) : K (x (φ n) : E) + T (x (φ n)) = (x (φ n) : E) := by
      change K (x (φ n) : E) + ((x (φ n) : E) - K (x (φ n) : E)) = _
      abel
    simpa only [Function.comp_def, add_zero, he] using ht
  have hyM : y ∈ M := hM.mem_of_tendsto hsum
    (Eventually.of_forall fun n => (x (φ n)).property)
  have hyL : L y = 0 := by
    have ht := L.continuous.continuousAt.tendsto.comp hsum
    exact tendsto_nhds_unique ht hsub
  have hy0 : y = 0 := by
    have hh : y ∈ M ⊓ L.ker := ⟨hyM,hyL⟩
    rw [hdis.eq_bot] at hh
    simpa only [Submodule.mem_bot] using hh
  have hy1 : ‖y‖ = 1 := by
    have ht := continuous_norm.continuousAt.tendsto.comp hsum
    have hh : Tendsto (fun n => ‖(x (φ n) : E)‖) atTop (𝓝 1) := by
      change Tendsto (fun n => ‖x (φ n)‖) atTop (𝓝 1)
      simpa only [hx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
    exact tendsto_nhds_unique ht hh
  simp [hy0] at hy1

private theorem closed_range_id_sub [CompleteSpace E] :
    IsClosed ((ContinuousLinearMap.id 𝕜 E - K).range : Set E) := by
  let L := ContinuousLinearMap.id 𝕜 E - K
  let : FiniteDimensional 𝕜 L.ker := finite_ker_id_sub K hK
  obtain ⟨M,hM⟩ := (Submodule.ClosedComplemented.of_finiteDimensional L.ker).exists_isTopCompl
  let : CompleteSpace M := hM.symm.isClosed.completeSpace_coe
  obtain ⟨c,hc⟩ := antilipschitz_on_complement K hK M hM.symm.isClosed hM.symm.isCompl.disjoint
  have he : (L.domRestrict M).range = L.range := by
    apply le_antisymm
    · rintro z ⟨x,rfl⟩
      exact ⟨(x:E),rfl⟩
    · rintro z ⟨x,rfl⟩
      obtain ⟨u,v,huv,_⟩ := Submodule.existsUnique_add_of_isCompl hM.isCompl x
      refine ⟨v,?_⟩
      change L (v:E) = L x
      rw [← huv,map_add,show L (u:E) = 0 from u.property,zero_add]
  rw [← he]
  exact hc.isClosed_range (L.domRestrict M).uniformContinuous

private theorem finite_coker_id_sub [CompleteSpace E] :
    (ContinuousLinearMap.id 𝕜 E - K).range.CoFG := by
  let L := ContinuousLinearMap.id 𝕜 E - K
  let : IsClosed (L.range : Set E) := closed_range_id_sub K hK
  let q := L.range.mkQL
  have he : (q ∘ K : E → E ⧸ L.range) = q := by
    funext x
    have hz : q (L x) = 0 := by
      change L x ∈ L.range.mkQ.ker
      rw [Submodule.ker_mkQ]
      exact ⟨x,rfl⟩
    change q (x - K x) = 0 at hz
    rw [map_sub,sub_eq_zero] at hz
    exact hz.symm
  have hq := hK.clm_comp q
  rw [he] at hq
  obtain ⟨C,hC,hN⟩ := hq
  have hop : IsOpenMap q := L.range.isOpenMap_mkQ
  have hC0 : C ∈ 𝓝 (0 : E ⧸ L.range) := by
    have hm : C ∈ Filter.map q (𝓝 (0:E)) := hN
    rwa [hop.map_nhds_eq q.continuous.continuousAt, map_zero] at hm
  exact FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) ⟨C,hC,hC0⟩

/-- The Riesz--Schauder Fredholm theorem for identity minus a compact map. -/
theorem isFredholm_id_sub_compact [CompleteSpace E] :
    (ContinuousLinearMap.id 𝕜 E - K).IsFredholm :=
  isFredholm_of_finite_ker_coker _ (finite_ker_id_sub K hK)
    (closed_range_id_sub K hK) (finite_coker_id_sub K hK)

end IdSub

/-- Separate left and right bounded parametrices modulo compact maps suffice. -/
theorem isFredholm_of_compact_parametrices [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (S R : F →L[𝕜] E)
    (hS : IsCompactOperator (ContinuousLinearMap.id 𝕜 E - S.comp T))
    (hR : IsCompactOperator (ContinuousLinearMap.id 𝕜 F - T.comp R)) : T.IsFredholm := by
  have hfS : (S.comp T).IsFredholm := by
    have h := isFredholm_id_sub_compact _ hS
    rwa [sub_sub_cancel] at h
  have hfR : (T.comp R).IsFredholm := by
    have h := isFredholm_id_sub_compact _ hR
    rwa [sub_sub_cancel] at h
  let : FiniteDimensional 𝕜 (S.comp T).ker := hfS.finite_ker
  have hk : T.ker ≤ (S.comp T).ker := by
    intro x hx
    have hx' : T x = 0 := hx
    change S (T x) = 0
    rw [hx',map_zero]
  have hr : (T.comp R).range ≤ T.range := by
    rintro x ⟨y,rfl⟩
    exact ⟨R y,rfl⟩
  let : (T.comp R).range.CoFG := hfR.finite_coker
  exact isFredholm_of_finite_ker_coker T (finiteDimensional_of_le hk)
    (Submodule.isClosed_mono_of_finiteDimensional_quotient hfR.isClosed_range hr)
    (CoFG.of_le hr hfR.finite_coker)

/-- Atkinson's theorem in terms of one actual continuous linear parametrix. -/
theorem isFredholm_iff_compact_parametrix [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) :
    T.IsFredholm ↔ ∃ S : F →L[𝕜] E,
      IsCompactOperator (ContinuousLinearMap.id 𝕜 E - S.comp T) ∧
      IsCompactOperator (ContinuousLinearMap.id 𝕜 F - T.comp S) := by
  constructor
  · intro h
    obtain ⟨S,hS⟩ := h.exists_isQuasiInverse
    refine ⟨S, ?_, ?_⟩
    · apply isCompactOperator_of_hasFiniteRange
      exact (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp
        (Setoid.symm hS.1))
    · apply isCompactOperator_of_hasFiniteRange
      exact (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp
        (Setoid.symm hS.2))
  · rintro ⟨S,hS,hR⟩
    exact isFredholm_of_compact_parametrices T S S hS hR

/-- A compact perturbation of a Fredholm operator is Fredholm. -/
theorem isFredholm_add_compact [CompleteSpace E] [CompleteSpace F]
    {T K : E →L[𝕜] F} (hT : T.IsFredholm) (hK : IsCompactOperator K) :
    (T+K).IsFredholm := by
  obtain ⟨S,hS,hR⟩ := (isFredholm_iff_compact_parametrix T).1 hT
  apply isFredholm_of_compact_parametrices (T+K) S S
  · rw [comp_add, ← sub_sub]
    exact hS.sub (hK.clm_comp S)
  · rw [add_comp, ← sub_sub]
    exact hR.sub (hK.comp_clm S)

/-- Index along a continuous family of Fredholm maps on a preconnected parameter space. -/
theorem index_eq_of_continuous_family [CompleteSpace E] [CompleteSpace F]
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (T : X → E →L[𝕜] F) (hT : Continuous T) (hf : ∀ x, (T x).IsFredholm)
    (x y : X) : (T x).index = (T y).index := by
  have hc : Continuous (fun z : X => (T z).index) :=
    continuous_iff_continuousAt.2 fun z => (hf z).index_continuousAt.comp hT.continuousAt
  exact PreconnectedSpace.constant (α := X) inferInstance hc

/-- The Fredholm index is invariant under arbitrary compact perturbation. -/
theorem index_add_compact [CompleteSpace E] [CompleteSpace F]
    {T K : E →L[𝕜] F} (hT : T.IsFredholm) (hK : IsCompactOperator K) :
    (T+K).index = T.index := by
  let A (t : ℝ) := T + (t:𝕜) • K
  have hc' : Continuous (fun t : ℝ => (t:𝕜)) := RCLike.continuous_ofReal
  have hc : Continuous A :=
    continuous_const.add (hc'.smul (continuous_const : Continuous (fun _ : ℝ => K)))
  have hf (t : ℝ) : (A t).IsFredholm := isFredholm_add_compact hT (hK.smul (t:𝕜))
  have h := index_eq_of_continuous_family A hc hf 1 0
  simpa only [A,RCLike.ofReal_one,one_smul,RCLike.ofReal_zero,zero_smul,add_zero] using h

/-- The Riesz--Schauder operator has Fredholm index zero. -/
theorem index_id_sub_compact [CompleteSpace E] (K : E →L[𝕜] E)
    (hK : IsCompactOperator K) : (ContinuousLinearMap.id 𝕜 E - K).index = 0 := by
  have h := index_add_compact
    (T := ContinuousLinearMap.id 𝕜 E) (K := -K)
    (ContinuousLinearEquiv.refl 𝕜 E).isFredholm hK.neg
  simpa [sub_eq_add_neg, LinearMap.index_id] using h

/-- An index-zero Fredholm map with zero kernel gives an actual bounded
linear isomorphism, not merely a formal inverse modulo compact operators. -/
def equivOfIndexZeroKer [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (hT : T.IsFredholm) (hi : T.index = 0) (hk : T.ker = ⊥) :
    E ≃L[𝕜] F := by
  let : FiniteDimensional 𝕜 (F ⧸ T.range) := hT.finite_coker
  have he : Module.finrank 𝕜 (F ⧸ T.range) = 0 := by
    rw [LinearMap.index_eq_finrank_sub,hk,finrank_bot] at hi
    exact_mod_cast (by omega : (Module.finrank 𝕜 (F ⧸ T.range) : ℤ) = 0)
  have hs : T.range = ⊤ := by
    have : Subsingleton (F ⧸ T.range) := Module.finrank_zero_iff.mp he
    apply top_unique
    intro x _
    have hx : x ∈ T.range.mkQ.ker := Subsingleton.elim (T.range.mkQ x) 0
    rwa [Submodule.ker_mkQ] at hx
  exact ContinuousLinearEquiv.ofBijective T hk hs

@[simp] theorem equivOfIndexZeroKer_apply [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) (hT : T.IsFredholm) (hi : T.index = 0) (hk : T.ker = ⊥) (x : E) :
    equivOfIndexZeroKer T hT hi hk x = T x := rfl

end TruthMines.Core.OperatorTheory.Fredholm
end
