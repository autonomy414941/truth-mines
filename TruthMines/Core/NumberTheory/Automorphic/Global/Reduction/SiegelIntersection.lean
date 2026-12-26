/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.SiegelCoordinates

/-! # Finiteness of intersections of adelic Siegel sets

The comparison uses the product formula, the determinant matching,
and actual archimedean unitary block preservation across large gaps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix Set NumberField Topology
open scoped Classical BigOperators Matrix
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Adele
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem zeroSum_reverse_bound (s t : Fin n→ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∑ i,s i=0) (ht : ∑ i,t i=0)
    (h : ∀ i,s i-t i ≤ B) : ∀ i,t i-s i ≤ (n:ℝ)*B := by
  intro i
  have hsum : (∑ j,(s j-t j))=0 := by rw [Finset.sum_sub_distrib,hs,ht,sub_self]
  have he := Finset.sum_erase_add (s:=Finset.univ) (fun j : Fin n=>s j-t j) (Finset.mem_univ i)
  rw [hsum] at he
  have hb : (∑ j ∈ Finset.univ.erase i,(s j-t j)) ≤ ∑ _j ∈ Finset.univ.erase i,B :=
    Finset.sum_le_sum fun j _=>h j
  have hc : ((Finset.univ.erase i).card:ℝ) ≤ n := by
    exact_mod_cast (show (Finset.univ.erase i).card ≤ n from by
      simp)
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  linarith [mul_le_mul_of_nonneg_right hc hB]

private theorem arch_intersection_eq
    (γ : GeneralLinearGroup (Fin n) K) (U W V : AdelicGL n K)
    (s t : Fin n→ℝ)
    (h : rationalGL n K γ=U*siegelDiagonal t*W*(siegelDiagonal s)⁻¹*V)
    (v : InfinitePlace K) :
    archEval v (rationalGL n K γ)=archFactor (archEval v U) (archEval v W) (archEval v V)
      (fun i=>s i/(Module.finrank ℚ K:ℝ)) (fun i=>t i/(Module.finrank ℚ K:ℝ)) := by
  rw [h,map_mul,map_mul,map_mul,map_mul,map_inv,archEval_siegelDiagonal,
    archEval_siegelDiagonal,← archScale_neg]
  rfl

private theorem finite_intersection_eq
    (γ : GeneralLinearGroup (Fin n) K) (U W V : AdelicGL n K)
    (s t : Fin n→ℝ)
    (h : rationalGL n K γ=U*siegelDiagonal t*W*(siegelDiagonal s)⁻¹*V)
    (i j : Fin n) :
    finiteEntryHeight (algebraMap K (Adele K) (γ.val i j))=
      finiteEntryHeight ((U*W*V).val i j) := by
  apply finiteEntryHeight_congr
  intro v
  have he := congrArg (adelicGLEval n (.fin v)) h
  rw [map_mul,map_mul,map_mul,map_mul,map_inv,finiteEval_siegelDiagonal,
    finiteEval_siegelDiagonal,mul_one,inv_one,mul_one,← map_mul,← map_mul] at he
  exact congrArg (fun g : PlaceGL n (.fin v)=>g.val i j) he

private theorem arch_norm_rational (v : InfinitePlace K) (γ : GeneralLinearGroup (Fin n) K)
    (i j : Fin n) :
    ‖(archEval v (rationalGL n K γ)).val i j‖=
      ‖(algebraMap K (Adele K) (γ.val i j)) (.inf v)‖ :=
  archEval_norm v _ _ _

private theorem archEntry_eq_zero_of_rational_zero (v : InfinitePlace K)
    (γ : GeneralLinearGroup (Fin n) K) {i j : Fin n} (h : γ.val i j=0) :
    (archEval v (rationalGL n K γ)).val i j=0 := by
  apply norm_eq_zero.mp
  rw [arch_norm_rational,h,map_zero]
  simp

private theorem scaled_chamber (s : Fin n→ℝ) (c : ℝ)
    (h : ∀ i j : Fin n,i.val+1=j.val → c ≤ s i-s j) :
    ∀ i j : Fin n, i ≤ j →
      s j/(Module.finrank ℚ K:ℝ)-s i/(Module.finrank ℚ K:ℝ) ≤
      (n:ℝ)*max 0 (- (c/(Module.finrank ℚ K:ℝ))) := by
  have hd : 0<(Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  intro i j hij
  apply chamber_reverse_bound _ (c/(Module.finrank ℚ K:ℝ)) _ (le_max_left _ _) (le_max_right _ _)
    _ hij
  intro a b hab
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (h a b hab) hd.le

/-- Uniform height bound for a rational translating matrix in an
intersection of two Siegel chambers, once the compact coordinates have
their uniform entry bounds. The estimate depends only on the chamber
and the compact family, not on either diagonal element. -/
theorem rational_siegelIntersection_entry_height
    (γ : GeneralLinearGroup (Fin n) K) (U W V : AdelicGL n K)
    (s t : Fin n→ℝ) (c M B : ℝ) (hM : 1 ≤ M) (hB : 1 ≤ B)
    (hs : ∑ i,s i=0) (ht : ∑ i,t i=0)
    (hsc : ∀ i j : Fin n,i.val+1=j.val → c ≤ s i-s j)
    (htc : ∀ i j : Fin n,i.val+1=j.val → c ≤ t i-t j)
    (hU : U.val.IsUpperTriangular) (hV : V.val.IsUpperTriangular)
    (hW : W∈adelicCompactGL n K)
    (hu : ∀ i j : Fin n,∀ v : InfinitePlace K,‖(U.val i j) (.inf v)‖ ≤ M)
    (hv : ∀ i j : Fin n,∀ v : InfinitePlace K,‖(V.val i j) (.inf v)‖ ≤ M)
    (hf : ∀ i j : Fin n,finiteEntryHeight ((U*W*V).val i j) ≤ B)
    (he : rationalGL n K γ=U*siegelDiagonal t*W*(siegelDiagonal s)⁻¹*V) :
    let D : ℝ := Module.finrank ℚ K
    let A := (n:ℝ)*max 0 (-(c/D))
    let H := max 1 ((n:ℝ)^2*M^2*Real.exp (2*A))
    let L := Real.log (B*H^(Module.finrank ℚ K))/D
    let J := (n:ℝ)*(L+2*A)
    let T := L+J+2*A
    let Q := max 1 ((n:ℝ)^2*M^2*Real.exp (J+max A ((n:ℝ)*T)))
    ∀ i j : Fin n,(algebraMap K (Adele K) (γ.val i j)).height ≤ B*Q^(Module.finrank ℚ K) := by
  dsimp only
  let D : ℝ := Module.finrank ℚ K
  let A := (n:ℝ)*max 0 (-(c/D))
  let H := max 1 ((n:ℝ)^2*M^2*Real.exp (2*A))
  let L := Real.log (B*H^(Module.finrank ℚ K))/D
  let J := (n:ℝ)*(L+2*A)
  let T := L+J+2*A
  let Q := max 1 ((n:ℝ)^2*M^2*Real.exp (J+max A ((n:ℝ)*T)))
  let x : Fin n→ℝ := fun i=>s i/D
  let y : Fin n→ℝ := fun i=>t i/D
  have hD : 0<D := by change 0<(Module.finrank ℚ K:ℝ); exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hH : 1 ≤ H := le_max_left _ _
  have hL : 0 ≤ L := div_nonneg
    (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hH))) hD.le
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hT : 0 ≤ T := by dsimp [T]; linarith
  have hx : ∀ i j : Fin n,i ≤ j → x j-x i ≤ A := scaled_chamber s c hsc
  have hy : ∀ i j : Fin n,i ≤ j → y j-y i ≤ A := scaled_chamber t c htc
  have hxsum : ∑ i,x i=0 := by dsimp only [x]; rw [← Finset.sum_div,hs,zero_div]
  have hysum : ∑ i,y i=0 := by dsimp only [y]; rw [← Finset.sum_div,ht,zero_div]
  have hfinite (i j : Fin n) : finiteEntryHeight (algebraMap K (Adele K) (γ.val i j)) ≤ B := by
    rw [finite_intersection_eq γ U W V s t he]
    exact hf i j
  have harchU (v : InfinitePlace K) (i j : Fin n) : ‖(archEval v U).val i j‖ ≤ M := by
    rw [archEval_norm]; exact hu i j v
  have harchV (v : InfinitePlace K) (i j : Fin n) : ‖(archEval v V).val i j‖ ≤ M := by
    rw [archEval_norm]; exact hv i j v
  have harchW (v : InfinitePlace K) (i j : Fin n) : ‖(archEval v W).val i j‖ ≤ 1 :=
    norm_unitary_entry (archEval_mem_unitary v W hW) i j
  have harchEq (v : InfinitePlace K) :
      archEval v (rationalGL n K γ)=archFactor (archEval v U) (archEval v W) (archEval v V) x y :=
    arch_intersection_eq γ U W V s t he v
  have hentry : ∀ i j : Fin n,γ.val i j ≠ 0 → -L ≤ y i-x j := by
    intro i j hij
    have h := rational_entry_exponent_lowerBound (γ.val i j) hij B H (y i-x j)
      hB hH (hfinite i j) (fun v=>by
        rw [← arch_norm_rational, harchEq]
        exact (archFactor_entry_chamber_bound _ _ _ x y M A (zero_le_one.trans hM)
          (harchU v) (harchV v) (harchW v) (archEval_upper v U hU) (archEval_upper v V hV)
          hx hy i j).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    simpa only [L,D,neg_div] using h
  have hdet : γ.val.det ≠ 0 := (GeneralLinearGroup.det γ).ne_zero
  obtain ⟨p,hp⟩ := matrix_exists_nonzero_matching γ.val hdet
  have hmatching := chamber_matching_bound x y A L hx hy p (fun i=>hentry i (p i) (hp i))
  have hforward : ∀ i,y i-x i ≤ J :=
    zeroSum_reverse_bound x y (L+2*A) (by positivity) hxsum hysum hmatching
  have hgap (v : InfinitePlace K) : ∀ a b : Fin n,a.val+1=b.val → T < x a-x b →
      ∀ i j : Fin n,i ≤ a → b ≤ j → (archEval v W).val i j=0 := by
    intro a b hab hg
    apply archFactor_unitary_respectsCut _ _ _ _ x y (harchEq v)
      (archEval_upper v U hU) (archEval_upper v V hV) (archEval_mem_unitary v W hW) a b hab
    intro i j hi hj
    exact archEntry_eq_zero_of_rational_zero v γ
      (chamber_largeGap_zero γ.val x y A L J hx hforward hentry a b hg i j hi hj)
  have hQ : 1 ≤ Q := le_max_left _ _
  intro i j
  apply height_le_of_finite_arch _ B Q (hfinite i j) hQ
  intro v
  rw [← arch_norm_rational, harchEq]
  exact (archFactor_norm_le _ _ _ x y M (J+max A ((n:ℝ)*T)) (zero_le_one.trans hM)
    (harchU v) (harchW v) (harchV v) i j
    (fun r l _ hw _=>chamber_entry_exponent_bound (archEval v W).val x y A J T
      hT hx hforward (hgap v) r l hw)).trans (le_max_right _ _)

private theorem finite_rational_matrix_height (C : ℝ) :
    {γ : GeneralLinearGroup (Fin n) K |
      ∀ i j : Fin n,(algebraMap K (Adele K) (γ.val i j)).height ≤ C}.Finite := by
  let S : Set K := {x | (algebraMap K (Adele K) x).height ≤ C}
  have hS := finite_rational_height_sublevel (K:=K) C
  let : Finite S := finite_coe_iff.mpr hS
  let f : (Fin n→Fin n→S)→Matrix (Fin n) (Fin n) K := fun m i j=>(m i j).val
  have hf : (range f).Finite := finite_range _
  refine (hf.preimage (f:=fun γ : GeneralLinearGroup (Fin n) K=>γ.val)
    (Set.injOn_of_injective Units.val_injective)).subset ?_
  intro γ hγ
  exact ⟨fun i j=>⟨γ.val i j,hγ i j⟩,rfl⟩

/-- The finite-intersection assertion of adelic Siegel reduction
(Goldfeld–Jacquet, Theorem 5.1): there are only finitely many rational
translating matrices for a fixed genuine Siegel set. -/
theorem finite_siegelSet_intersections (U : Set ((Pattern.full n).grp (Adele K)))
    (T : Set (Fin n→Idele K)) (c : ℝ) (hU : IsCompact U) (hT : IsCompact T) :
    {γ : GeneralLinearGroup (Fin n) K |
      ∃ g∈siegelSet U T c,rationalGL n K γ*g∈siegelSet U T c}.Finite := by
  obtain ⟨S,hS,hcoords,hupper⟩ := exists_compact_upperCoordinates U T hU hT
  obtain ⟨M,hM,hbound⟩ := exists_compact_matrixEntry_bound S hS
  let C : Set (AdelicGL n K) :=
    (fun p : AdelicGL n K×AdelicGL n K×AdelicGL n K=>p.1*p.2.1*p.2.2) ''
      (S×ˢ((adelicCompactGL n K : Set (AdelicGL n K))×ˢS))
  have hC : IsCompact C := (hS.prod ((isCompact_adelicCompactGL n K).prod hS)).image
    ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul (continuous_snd.comp continuous_snd))
  obtain ⟨B,hB,hCbound⟩ := exists_compact_matrixEntry_bound C hC
  let D : ℝ := Module.finrank ℚ K
  let A := (n:ℝ)*max 0 (-(c/D))
  let H := max 1 ((n:ℝ)^2*M^2*Real.exp (2*A))
  let L := Real.log (B*H^(Module.finrank ℚ K))/D
  let J := (n:ℝ)*(L+2*A)
  let P := L+J+2*A
  let Q := max 1 ((n:ℝ)^2*M^2*Real.exp (J+max A ((n:ℝ)*P)))
  refine (finite_rational_matrix_height (K:=K) (n:=n) (B*Q^(Module.finrank ℚ K))).subset ?_
  intro γ hγ
  obtain ⟨g,hg,hγg⟩ := hγ
  obtain ⟨u,hu,q,hq,s,hs,hsc,k,hk,hg'⟩ := hg
  obtain ⟨u',hu',q',hq',t,ht,htc,l,hl,hγg'⟩ := hγg
  let X := u'.val*ideleDiag q'
  let Y := (u.val*ideleDiag q)⁻¹
  let W := l*k⁻¹
  have hX : X∈S := (hcoords u' hu' q' hq'.1).1
  have hY : Y∈S := (hcoords u hu q hq.1).2
  have hW : W∈adelicCompactGL n K := (adelicCompactGL n K).mul_mem hl ((adelicCompactGL n K).inv_mem hk)
  have hXYZ : X*W*Y∈C := ⟨(X,W,Y),⟨hX, hW,hY⟩,rfl⟩
  have he : rationalGL n K γ=X*siegelDiagonal t*W*(siegelDiagonal s)⁻¹*Y := by
    calc
      _ = (rationalGL n K γ*g)*g⁻¹ := by group
      _ = _ := by rw [hγg',hg']; dsimp [X,W,Y]; group
  exact rational_siegelIntersection_entry_height γ X W Y s t c M B hM hB hs ht hsc htc
    (hupper _ hX) (hupper _ hY) hW
    (fun i j=>(hbound _ hX i j).2) (fun i j=>(hbound _ hY i j).2)
    (fun i j=>(finiteEntryHeight_le_height _).trans (hCbound _ hXYZ i j).1) he

/-- Goldfeld–Jacquet, *Automorphic Representations and L-functions for
GL(n)*, §5, Theorem 5.1. A single adelic Siegel set covers the full
determinant-module-one quotient by rational translates, and any
compact-coordinate Siegel set has finitely many intersecting translates. -/
theorem adelic_siegel_reduction (r : ℕ) :
    ∃ U : Set ((Pattern.full (r+1)).grp (Adele K)),
    ∃ T : Set (Fin (r+1)→Idele K), ∃ c : ℝ,
      IsCompact U ∧ IsCompact T ∧
      siegelSet U T c ⊆ normOneGL (r+1) K ∧
      (∀ g : normOneGL (r+1) K,∃ γ : GeneralLinearGroup (Fin (r+1)) K,
        rationalGL (r+1) K γ*g.val∈siegelSet U T c) ∧
      {γ : GeneralLinearGroup (Fin (r+1)) K |
        ∃ g∈siegelSet U T c,rationalGL (r+1) K γ*g∈siegelSet U T c}.Finite := by
  obtain ⟨U,T,c,hU,hT,hcov⟩ := exists_siegelSet_cover (K:=K) r
  exact ⟨U,T,c,hU,hT,siegelSet_subset_normOne U T c,hcov,finite_siegelSet_intersections U T c hU hT⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
