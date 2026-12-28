module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Flat cohomology of the actual central rectangular endomorphism blocks

The following contractions use the existing two-sided Fourier inverse
of the genuine fixed-fibre derivative, including its finite mean, and
restore full lattice equivariance by the actual deck average.
-/

@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section

local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M" => ppavFixedRectSections
local notation "D" => ppavFixedRectD
local notation "S" => ppavFixedRectS
local notation "P" => ppavFixedRectP
local notation "M₀" => ppavFixedRectSections (0 : Fin 3 → ℤ)

/-- The actual rectangular two-form closedness in every ordered triple. -/
private def ppavRectClosed2 (d : Fin 3 → ℤ) (b : Fin 3 → ℂ)
    (u : Fin 3 → Fin 3 → M d) : Prop :=
  ∀ i k l, D d b i (u k l) - D d b k (u i l) + D d b l (u i k) = 0

private def ppavRectBoundary2 (d : Fin 3 → ℤ) (b : Fin 3 → ℂ)
    (w : Fin 3 → M d) (i k : Fin 3) : M d :=
  D d b i (w k) - D d b k (w i)

private theorem ppavRectBoundary2_closed (d : Fin 3 → ℤ) (b : Fin 3 → ℂ)
    (w : Fin 3 → M d) : ppavRectClosed2 d b (ppavRectBoundary2 d b w) := by
  intro i k l
  simp only [ppavRectBoundary2,map_sub]
  rw [ppavFixedRectD_comm d b i k,ppavFixedRectD_comm d b i l,ppavFixedRectD_comm d b k l]
  abel

/-- The true rectangular Fourier homotopy in degree two, for an arbitrary
flat direction and an arbitrary closed alternating two-form. -/
private theorem ppavFixedRect_flat_reduce_two (d : Fin 3 → ℤ) (b : Fin 3 → ℂ)
    (j : Fin 3) (hj : d j = 0) (hb : ‖b j‖ < 3 * Real.pi / 2)
    (u : Fin 3 → Fin 3 → M d) (hdiag : ∀ i, u i i = 0)
    (hanti : ∀ i k, u i k = -u k i) (hc : ppavRectClosed2 d b u) :
    ∃ w : Fin 3 → M d, ∀ i k,
      u i k - ppavRectBoundary2 d b w i k = P d j hj (u i k) := by
  let w i := S d j hj (b j) hb (u j i)
  refine ⟨w,fun i k => ?_⟩
  dsimp only [ppavRectBoundary2,w]
  by_cases hi : i=j
  · subst i
    rw [hdiag j,map_zero,map_zero,sub_zero,(ppavFixedRect_flat_inverse d b j hj hb (u j k)).1]
    abel
  by_cases hk : k=j
  · subst k
    rw [hdiag j,map_zero,map_zero,zero_sub,(ppavFixedRect_flat_inverse d b j hj hb (u j i)).1]
    rw [hanti i j,map_neg]
    abel
  have he : D d b i (u j k)-D d b k (u j i)=D d b j (u i k) := by
    have hh := hc j i k
    calc
      _ = D d b j (u i k) -
          (D d b j (u i k)-D d b i (u j k)+D d b k (u j i)) := by abel
      _ = _ := by rw [hh,sub_zero]
  rw [← ppavFixedRectS_commD d b j i hj hb hi,
    ← ppavFixedRectS_commD d b j k hj hb hk,← map_sub,he,
    (ppavFixedRect_flat_inverse d b j hj hb (u i k)).2]
  abel

private theorem ppavFlatMean_commD (d : Fin 3 → ℤ) (b : Fin 3 → ℂ)
    (j i : Fin 3) (hj : d j=0) (hb:‖b j‖<3*Real.pi/2) (f:M d) :
    P d j hj (D d b i f)=D d b i (P d j hj f) := by
  have h (x:M d) : P d j hj x = x-D d b j (S d j hj (b j) hb x) := by
    rw [(ppavFixedRect_flat_inverse d b j hj hb x).1]
    abel
  have he : S d j hj (b j) hb (D d b i f)=D d b i (S d j hj (b j) hb f) := by
    by_cases hi:i=j
    · subst i
      exact (ppavFixedRect_flat_inverse d b j hj hb f).2.trans
        (ppavFixedRect_flat_inverse d b j hj hb f).1.symm
    · exact ppavFixedRectS_commD d b j i hj hb hi f
  rw [h,h,he,map_sub,ppavFixedRectD_comm d b j i]

private theorem ppavRectMean_closed_two (d : Fin 3 → ℤ) (b : Fin 3 → ℂ)
    (j:Fin 3) (hj:d j=0) (hb:‖b j‖<3*Real.pi/2)
    (u:Fin 3→Fin 3→M d) (hc:ppavRectClosed2 d b u) :
    ppavRectClosed2 d b (fun i k=>P d j hj (u i k)) := by
  intro i k l
  rw [←ppavFlatMean_commD d b j i hj hb,←ppavFlatMean_commD d b j k hj hb,
    ←ppavFlatMean_commD d b j l hj hb,←map_sub,←map_add,hc i k l,map_zero]

/-- A genuine nonzero flat weight kills the entire degree-two group,
including the constant Fourier mode. -/
private theorem ppavFixedRect_flat_nonzero_exact_two (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (j:Fin 3) (hj:d j=0) (hb:‖b j‖<3*Real.pi/2) (hn:b j≠0)
    (u:Fin 3→Fin 3→M d) (hd:∀ i,u i i=0) (ha:∀ i k,u i k= -u k i)
    (hc:ppavRectClosed2 d b u) :
    ∃ w:Fin 3→M d,∀ i k,ppavRectBoundary2 d b w i k=u i k := by
  obtain ⟨w,hw⟩:=ppavFixedRect_flat_reduce_two d b j hj hb u hd ha hc
  let u' i k:=P d j hj (u i k)
  have hc':ppavRectClosed2 d b u':=ppavRectMean_closed_two d b j hj hb u hc
  let v i:=(b j)⁻¹ • u' j i
  have hv (i k:Fin 3):ppavRectBoundary2 d b v i k=u' i k:=by
    have he:D d b i (u' j k)-D d b k (u' j i)=D d b j (u' i k):=by
      have h:=hc' j i k
      calc
        _ = D d b j (u' i k)-
            (D d b j (u' i k)-D d b i (u' j k)+D d b k (u' j i)) := by abel
        _ = _ := by rw [h,sub_zero]
    dsimp only [ppavRectBoundary2,v]
    rw [map_smul,map_smul]
    calc
      _ = (b j)⁻¹ • (D d b i (u' j k)-D d b k (u' j i)) :=
        (smul_sub (b j)⁻¹ (D d b i (u' j k)) (D d b k (u' j i))).symm
      _ = (b j)⁻¹ • D d b j (P d j hj (u i k)) := by rw [he]
      _ = _ := by rw [ppavFixedRectP_onMean d b j hj,smul_smul,inv_mul_cancel₀ hn,one_smul]
  refine ⟨fun i=>w i+v i,fun i k=>?_⟩
  have h:=hw i k
  change u i k-ppavRectBoundary2 d b w i k=u' i k at h
  calc
    _ = ppavRectBoundary2 d b w i k+ppavRectBoundary2 d b v i k := by
      simp only [ppavRectBoundary2,map_add]
      abel
    _ = _ := by rw [hv,←h];abel

/-- For a nonresonant genuine rectangular character no Fourier mode
survives. The actual character conjugacy reduces to the small shift. -/
private theorem ppavFixedRect_nonresonant_exact_two (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (j:Fin 3) (hj:d j=0) (hn:∀ m:ℤ×ℤ,b j+d5DoubleModeLinear m≠0)
    (u:Fin 3→Fin 3→M d) (hd:∀ i,u i i=0) (ha:∀ i k,u i k= -u k i)
    (hc:ppavRectClosed2 d b u) :
    ∃ w:Fin 3→M d,∀ i k,ppavRectBoundary2 d b w i k=u i k := by
  obtain ⟨m,hm⟩:=d5FlatCharacter_small (b j)
  let C:=ppavFixedChar d j m
  let C':=ppavFixedChar d j (-m)
  let b':=ppavShiftWeight b j m
  let u' i k:=C' (u i k)
  have hd':∀ i,u' i i=0:=by intro i;dsimp only [u'];rw [hd,map_zero]
  have ha':∀ i k,u' i k= -u' k i:=by intro i k;dsimp only [u'];rw [ha i k,map_neg]
  have hc':ppavRectClosed2 d b' u':=by
    intro i k l
    apply ppavFixedChar_injective d j m
    dsimp only [u',C',b']
    rw [map_add,map_sub,←ppavFixedChar_D,←ppavFixedChar_D,←ppavFixedChar_D,
      ppavFixedChar_inverse,ppavFixedChar_inverse,ppavFixedChar_inverse,hc,map_zero]
  have hb':‖b' j‖<3*Real.pi/2:=by
    change ‖ppavShiftWeight b j m j‖<_
    rw [ppavShiftWeight_self,add_comm]
    exact hm
  have hn':b' j≠0:=by change ppavShiftWeight b j m j≠0;rw [ppavShiftWeight_self];exact hn m
  obtain ⟨w,hw⟩:=ppavFixedRect_flat_nonzero_exact_two d b' j hj hb' hn' u' hd' ha' hc'
  refine ⟨fun i=>C (w i),fun i k=>?_⟩
  dsimp only [ppavRectBoundary2,C]
  rw [ppavFixedChar_D,ppavFixedChar_D,←map_sub]
  change C (ppavRectBoundary2 d b' w i k)=u i k
  rw [hw]
  exact ppavFixedChar_inverse d j m (u i k)

private theorem ppavRectMean_closed_one (d : Fin 3 → ℤ) (b : Fin 3 → ℂ)
    (j:Fin 3) (hj:d j=0) (hb:‖b j‖<3*Real.pi/2)
    (u:Fin 3→M d) (hc:∀ i k,D d b i (u k)=D d b k (u i)) :
    ∀ i k,D d b i (P d j hj (u k))=D d b k (P d j hj (u i)) := by
  intro i k
  rw [←ppavFlatMean_commD d b j i hj hb,←ppavFlatMean_commD d b j k hj hb,hc]

/-- The full rectangular constant representative in genuine degree one. -/
private theorem ppavFlatConst_rep_one (u:Fin 3→M₀)
    (hc:∀ i k,D 0 0 i (u k)=D 0 0 k (u i)) :
    ∃ w:M₀,∀ i,u i-D 0 0 i w=ppavTraceConst (ppavTraceMean 0 1 2 (u i)) := by
  obtain ⟨w₁,h₁⟩:=ppavFixedRect_flat_reduce 0 0 1 rfl ppavZeroShiftSmall u hc
  let u₁ i:=P 0 1 rfl (u i)
  obtain ⟨w₂,h₂⟩:=ppavFixedRect_flat_reduce 0 0 2 rfl ppavZeroShiftSmall u₁
    (ppavRectMean_closed_one 0 0 1 rfl ppavZeroShiftSmall u hc)
  let u₂ i:=P 0 2 rfl (u₁ i)
  obtain ⟨w₃,h₃⟩:=ppavFixedRect_flat_reduce 0 0 0 rfl ppavZeroShiftSmall u₂
    (ppavRectMean_closed_one 0 0 2 rfl ppavZeroShiftSmall u₁
      (ppavRectMean_closed_one 0 0 1 rfl ppavZeroShiftSmall u hc))
  refine ⟨w₁+w₂+w₃,fun i=>?_⟩
  have he : u i-D 0 0 i (w₁+w₂+w₃) =
      u i-D 0 0 i w₁-D 0 0 i w₂-D 0 0 i w₃ := by simp only [map_add];abel
  rw [he,h₁ i]
  change u₁ i-D 0 0 i w₂-D 0 0 i w₃=_
  rw [h₂ i]
  change u₂ i-D 0 0 i w₃=_
  rw [h₃ i]
  exact ppavTraceMean_allMean 0 1 2 (by decide) (by decide) (by decide) (u i)

/-- The corresponding degree-two constant representative. -/
private theorem ppavFlatConst_rep_two (u:Fin 3→Fin 3→M₀)
    (hd:∀ i,u i i=0) (ha:∀ i k,u i k= -u k i) (hc:ppavRectClosed2 0 0 u) :
    ∃ w:Fin 3→M₀,∀ i k,u i k-ppavRectBoundary2 0 0 w i k=
      ppavTraceConst (ppavTraceMean 0 1 2 (u i k)) := by
  obtain ⟨w₁,h₁⟩:=ppavFixedRect_flat_reduce_two 0 0 1 rfl ppavZeroShiftSmall u hd ha hc
  let u₁ i k:=P 0 1 rfl (u i k)
  have hd₁:∀ i,u₁ i i=0:=by intro i;dsimp only [u₁];rw [hd,map_zero]
  have ha₁:∀ i k,u₁ i k= -u₁ k i:=by intro i k;dsimp only [u₁];rw [ha i k,map_neg]
  have hc₁:ppavRectClosed2 0 0 u₁:=ppavRectMean_closed_two 0 0 1 rfl ppavZeroShiftSmall u hc
  obtain ⟨w₂,h₂⟩:=ppavFixedRect_flat_reduce_two 0 0 2 rfl ppavZeroShiftSmall u₁ hd₁ ha₁ hc₁
  let u₂ i k:=P 0 2 rfl (u₁ i k)
  have hd₂:∀ i,u₂ i i=0:=by intro i;dsimp only [u₂];rw [hd₁,map_zero]
  have ha₂:∀ i k,u₂ i k= -u₂ k i:=by intro i k;dsimp only [u₂];rw [ha₁ i k,map_neg]
  have hc₂:ppavRectClosed2 0 0 u₂:=ppavRectMean_closed_two 0 0 2 rfl ppavZeroShiftSmall u₁ hc₁
  obtain ⟨w₃,h₃⟩:=ppavFixedRect_flat_reduce_two 0 0 0 rfl ppavZeroShiftSmall u₂ hd₂ ha₂ hc₂
  refine ⟨fun i=>w₁ i+w₂ i+w₃ i,fun i k=>?_⟩
  have he : u i k-ppavRectBoundary2 0 0 (fun i=>w₁ i+w₂ i+w₃ i) i k =
      (u i k-ppavRectBoundary2 0 0 w₁ i k)-ppavRectBoundary2 0 0 w₂ i k-
        ppavRectBoundary2 0 0 w₃ i k := by simp only [ppavRectBoundary2,map_add];abel
  rw [he,h₁ i k]
  change u₁ i k-ppavRectBoundary2 0 0 w₂ i k-ppavRectBoundary2 0 0 w₃ i k=_
  rw [h₂ i k]
  change u₂ i k-ppavRectBoundary2 0 0 w₃ i k=_
  rw [h₃ i k]
  exact ppavTraceMean_allMean 0 1 2 (by decide) (by decide) (by decide) (u i k)

end
end TruthMines.Results.WeakSemiregularityObstruction
