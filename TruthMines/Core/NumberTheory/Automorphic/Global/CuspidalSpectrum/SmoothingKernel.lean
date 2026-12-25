/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.CuspUnfolding
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.SiegelKernelGeometry

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical BigOperators ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
local notation "N" => Pattern.grp (Pattern.full (r+1)) (Adele K)
local notation "D" => normOneTorus (r+1) K
local notation "H" => normOneBorel (r+1) K
local notation "G" => AdelicGL (r+1) K
local notation "L" => adelicCompactGL (r+1) K

theorem ideleDiag_inv (t : Fin (r+1)→Idele K) : ideleDiag t⁻¹=(ideleDiag t)⁻¹ := by
  unfold ideleDiag
  rw [←map_inv]
  congr 1

theorem ideleDiag_commute (t v : Fin (r+1)→Idele K) : Commute (ideleDiag t) (ideleDiag v) := by
  show ideleDiag t*ideleDiag v=ideleDiag v*ideleDiag t
  rw [←ideleDiag_mul,←ideleDiag_mul,mul_comm]

def cuspKernelSlice (T : RestrictedGLTest (r+1) K) (g : G) (t : D) (k : G) : N→ℂ :=
  fun v=>T.eval (g⁻¹*v.val*ideleDiag t.val*k⁻¹)

theorem cuspKernelSlice_continuous (T : RestrictedGLTest (r+1) K) (g : G) (t : D) (k : G) :
    Continuous (cuspKernelSlice T g t k) := by
  exact T.continuous.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul continuous_const)

theorem cuspKernelSlice_compact (T : RestrictedGLTest (r+1) K) (g : G) (t : D) (k : G) :
    HasCompactSupport (cuspKernelSlice T g t k) := by
  have he : cuspKernelSlice T g t k=(fun v : N=>T.eval (g⁻¹*v.val*(ideleDiag t.val*k⁻¹))) := by
    funext v
    simp [cuspKernelSlice,mul_assoc]
  rw [he]
  exact T.rootSlice_compact (Pattern.full (r+1)) g _

theorem compact_torus_support (T : RestrictedGLTest (r+1) K)
    {Q : Set (Fin (r+1)→Idele K)} (hQ : IsCompact Q) :
    ∃ C : Set D,IsCompact C ∧
      ∀ (u : N) (q : D),q.val∈Q →
        ∀ (s : Fin (r+1)→ℝ) (hs : ∑ i,s i=0) (k₀ : G),k₀∈L →
        ∀ (t : D) (k : G),k∈L →
          (siegelTorus s hs)⁻¹*t∉C →
          cuspKernelSlice T (u.val*ideleDiag q.val*siegelDiagonal s*k₀) t k=0 := by
  let Q₀ : Set D := (Subtype.val : D→Fin (r+1)→Idele K) ⁻¹' Q
  have hQ₀ : IsCompact Q₀ := (isClosed_normOneTorus (K:=K) (n:=r+1)).isClosedEmbedding_subtypeVal.isCompact_preimage hQ
  let S : Set G := (L:Set G)*tsupport T.eval*(L:Set G)
  have hS : IsCompact S := ((isCompact_adelicCompactGL _ _).mul T.hasCompactSupport).mul (isCompact_adelicCompactGL _ _)
  let W : Set H := (fun b : H=>b.val.val) ⁻¹' S
  have hW : IsCompact W := ((isClosed_normOneGL (K:=K) (r+1)).isClosedEmbedding_subtypeVal.comp
    (isClosed_normOneBorel (K:=K) (n:=r+1)).isClosedEmbedding_subtypeVal).isCompact_preimage hS
  let R := borelDiagonal '' W
  let C := Q₀*R
  refine ⟨C,hQ₀.mul (hW.image continuous_borelDiagonal),?_⟩
  intro u q hq s hs k₀ hk₀ t k hk hnot
  funext v
  by_contra hne
  let a := siegelTorus (K:=K) s hs
  let g := u.val*ideleDiag q.val*siegelDiagonal s*k₀
  let d := (q*a)⁻¹*t
  let v' := torusConjugation ((q*a)⁻¹).val (u⁻¹*v)
  let b := borelElement d v'
  have he : b.val.val=k₀*(g⁻¹*v.val*ideleDiag t.val*k⁻¹)*k := by
    simp only [b,borelElement_val,v',torusConjugation_val,d,Subgroup.coe_mul,Subgroup.coe_inv,
      ideleDiag_mul,ideleDiag_inv,ideleDiag_siegelTorus,a,g]
    group
  have hWb : b∈W := by
    change b.val.val∈S
    rw [he]
    exact ⟨_,⟨k₀,hk₀,_,subset_tsupport _ hne,rfl⟩,k,hk,rfl⟩
  apply hnot
  refine ⟨q,hq,borelDiagonal b,⟨b,hWb,rfl⟩,?_⟩
  rw [show borelDiagonal b=d from borelDiagonal_borelElement d v']
  change q*((q*a)⁻¹*t)=a⁻¹*t
  rw [_root_.mul_inv_rev,mul_assoc a⁻¹,mul_left_comm q a⁻¹,mul_inv_cancel_left]

theorem compact_all_block_domains :
    ∃ W : Set N,IsCompact W ∧
      ∀ k : Fin r,blockRationalDomain (K:=K) (maximalParabolicBlockFn (r+1) (k.val+1))
        (isProperParabolicBlockFn_maximal (by omega) (by omega)).1⊆W := by
  choose C hC hsub using fun k : Fin r=>blockRationalDomain_subset_compact (K:=K)
    (maximalParabolicBlockFn (r+1) (k.val+1)) (isProperParabolicBlockFn_maximal (by omega) (by omega)).1
  exact ⟨⋃ k,C k,isCompact_iUnion hC,fun k _ hx=>mem_iUnion.mpr ⟨k,hsub k hx⟩⟩

set_option maxHeartbeats 800000 in
/-- A single compact idelic shell and one constant work for all genuine
corrected maximal-gap kernels arising in the convolution integral on a
fixed Siegel set. There is no compact-support or Schwartz-family
assumption on the cusp function. -/
theorem corrected_cuspKernel_uniform (T : RestrictedGLTest (r+1) K)
    {U : Set N} {Q : Set (Fin (r+1)→Idele K)} (hU : IsCompact U) (hQ : IsCompact Q)
    (c : ℝ) (m : ℕ) :
    ∃ C : Set D,IsCompact C ∧ ∃ E≥0,
      ∀ u∈U,∀ (q : D),q.val∈Q →
        ∀ (s : Fin (r+1)→ℝ) (hs : ∑ i,s i=0),
        (∀ i j : Fin (r+1),i.val+1=j.val→c≤s i-s j) →
        ∀ k₀∈L,∀ (t : D),∀ k∈L,∀ cut : Fin r,IsMaxGap s cut →
        let b := maximalParabolicBlockFn (r+1) (cut.val+1)
        let hb := (isProperParabolicBlockFn_maximal (by omega) (by omega)).1
        let F := cuspKernelSlice T (u.val*ideleDiag q.val*siegelDiagonal s*k₀) t k
        ∀ w∈blockRationalDomain b hb,
          ‖unipotentPeriod (Pattern.full (r+1)) F w-radicalPeriodAverage b hb F w‖≤
          if (siegelTorus s hs)⁻¹*t∈C then chamberDelta s*E*(chamberBeta s^m)⁻¹ else 0 := by
  obtain ⟨C,hC,hShell⟩ := compact_torus_support T hQ
  obtain ⟨W,hW,hWsub⟩ := compact_all_block_domains (K:=K) (r:=r)
  obtain ⟨U',hU',hUconj⟩ := compact_chamberConjugates hU c
  obtain ⟨W',hW',hWconj⟩ := compact_chamberConjugates hW c
  let CL : Set G := ((Subtype.val : N→G) '' U')*(ideleDiag '' Q)*(L:Set G)
  let CR : Set G := ((Subtype.val : N→G) '' W')*((fun t : D=>ideleDiag t.val) '' C)*(L:Set G)⁻¹
  have hCL : IsCompact CL := ((hU'.image continuous_subtype_val).mul (hQ.image continuous_ideleDiag)).mul
    (isCompact_adelicCompactGL _ _)
  have hCR : IsCompact CR := ((hW'.image continuous_subtype_val).mul
    (hC.image (continuous_ideleDiag.comp continuous_subtype_val))).mul (isCompact_adelicCompactGL _ _).inv
  obtain ⟨E,hE,hbound⟩ := T.corrected_unipotent_kernel_rapid (m:=m) c (hCL.prod hCR)
  refine ⟨C,hC,E,hE,?_⟩
  intro u hu q hq s hs hch k₀ hk₀ t k hk cut hcut b hb F w hw
  let a := siegelTorus (K:=K) s hs
  by_cases ht : a⁻¹*t∈C
  · rw [ite_eq_left ht]
    let z₁ := (chamberConjugation s u).val*ideleDiag q.val*k₀
    let z₂ := (chamberConjugation s w).val*ideleDiag (a⁻¹*t).val*k⁻¹
    have hz₁ : z₁∈CL := ⟨_,⟨_,⟨_,hUconj u hu s hch,rfl⟩,_,⟨_,hq,rfl⟩,rfl⟩,k₀,hk₀,rfl⟩
    have hz₂ : z₂∈CR := ⟨_,⟨_,⟨_,hWconj w (hWsub cut hw) s hch,rfl⟩,_,⟨_,ht,rfl⟩,rfl⟩,
      k⁻¹,Set.inv_mem_inv.mpr hk,rfl⟩
    let A : N→ℂ := fun v=>T.eval (z₁⁻¹*(siegelDiagonal s)⁻¹*v.val*siegelDiagonal s*z₂)
    have hcomm : (ideleDiag q.val)⁻¹*(siegelDiagonal s : G)⁻¹ =
        (siegelDiagonal s)⁻¹*(ideleDiag q.val)⁻¹ :=
      (ideleDiag_commute q.val (fun i=>moduleCenter K (s i))).inv_inv.eq
    have he (v : N) : A v=F (v*w) := by
      dsimp only [A,F,cuspKernelSlice,z₁,z₂]
      apply congrArg T.eval
      simp only [chamberConjugation_val,Subgroup.coe_mul,Subgroup.coe_inv,ideleDiag_mul,ideleDiag_inv,ideleDiag_siegelTorus,a]
      calc
        _ = k₀⁻¹*((ideleDiag q.val)⁻¹*(siegelDiagonal s)⁻¹)*u.val⁻¹*v.val*w.val*ideleDiag t.val*k⁻¹ := by group
        _ = k₀⁻¹*((siegelDiagonal s)⁻¹*(ideleDiag q.val)⁻¹)*u.val⁻¹*v.val*w.val*ideleDiag t.val*k⁻¹ := by rw [hcomm]
        _ = _ := by group
    have hp (v : N) : unipotentPeriod (Pattern.full (r+1)) A v =
        unipotentPeriod (Pattern.full (r+1)) F (v*w) := by
      unfold unipotentPeriod
      apply tsum_congr
      intro γ
      rw [he,mul_assoc]
    have ha : radicalPeriodAverage b hb A 1=radicalPeriodAverage b hb F w := by
      unfold radicalPeriodAverage
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v=>by
        change unipotentPeriod (Pattern.full (r+1)) A (radicalInclusion b hb v*1) =
          unipotentPeriod (Pattern.full (r+1)) F (radicalInclusion b hb v*w)
        rw [hp,mul_one]
    have hh := hbound (z₁,z₂) ⟨hz₁,hz₂⟩ s hch cut hcut
    change ‖unipotentPeriod (Pattern.full (r+1)) A 1-radicalPeriodAverage b hb A 1‖≤_ at hh
    rwa [hp,one_mul,ha] at hh
  · rw [ite_eq_right ht]
    have he : F=0 := hShell u q hq s hs k₀ hk₀ t k hk ht
    rw [he]
    simp [unipotentPeriod,radicalPeriodAverage]

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

end
end
