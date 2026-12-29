module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatRectCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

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

/-- Translation of the genuine degree-zero normalized rectangular
coefficient commutes with every shifted flat derivative. -/
private theorem ppavFlatTranslate_D (q:PV) (b:Fin 3→ℂ) (i:Fin 3) (f:M₀) :
    D 0 b i (ppavTraceTranslate q f)=ppavTraceTranslate q (D 0 b i f) := by
  apply Subtype.ext
  funext z
  change d5RectD i (fun z=>f.val (z+q)) z+_ * _=d5RectD i f.val (z+q)+_ * _
  rw [←d5RectD_translate i f.val z q (f.property.1.differentiable (by simp) (z+q))]
  simp [ppavRectLift,ppavTraceTranslate]

/-- The full lattice on flat normalized coefficients, including the actual
characters of the endomorphism blocks. The rectangular even generators
act trivially, so this is the same finite deck averaging used for the
incidence cohomology. -/
private def ppavFlatCharacterDeck (χ:LL→ℂ) (h0:χ 0=1)
    (hadd:∀ L K,χ (L+K)=χ L*χ K)
    (hX:∀ a,χ (d5LatticeEvenX a)=1) (hY:∀ a,χ (d5LatticeEvenY a)=1) :
    ppavIncidenceDeck M₀ where
  T L:=χ L • ppavTraceTranslate (ppavZCoord L.val)
  zero f:=by
    apply Subtype.ext
    funext v
    change χ 0*f.val (v+ppavZCoord (0:LL).val)=f.val v
    simp [h0]
  add L K f:=by
    apply Subtype.ext
    funext v
    change χ L*(χ K*f.val ((v+ppavZCoord L.val)+ppavZCoord K.val))=
      χ (L+K)*f.val (v+ppavZCoord (L+K).val)
    rw [hadd,mul_assoc,Submodule.coe_add,map_add,add_assoc]
  evenX a f:=by
    apply Subtype.ext
    funext v
    change χ (d5LatticeEvenX a)*f.val (v+ppavZCoord (d5LatticeEvenX a).val)=f.val v
    rw [hX,d5LatticeEvenX_shift,one_mul,f.property.2.1]
  evenY a f:=by
    apply Subtype.ext
    funext v
    change χ (d5LatticeEvenY a)*f.val (v+ppavZCoord (d5LatticeEvenY a).val)=f.val v
    rw [hY,d5LatticeEvenY_shift,one_mul,f.property.2.2]
    simp [d5AxisPhase]

private theorem ppavFlatCharacterDeck_D (χ:LL→ℂ) (h0:χ 0=1)
    (ha:∀ L K,χ (L+K)=χ L*χ K)
    (hx:∀ a,χ (d5LatticeEvenX a)=1) (hy:∀ a,χ (d5LatticeEvenY a)=1)
    (b:Fin 3→ℂ) (i:Fin 3) (L:LL) (f:M₀) :
    let A:=ppavFlatCharacterDeck χ h0 ha hx hy
    A.T L (D 0 b i f)=D 0 b i (A.T L f) := by
  change χ L • ppavTraceTranslate (ppavZCoord L.val) (D 0 b i f)=
    D 0 b i (χ L • ppavTraceTranslate (ppavZCoord L.val) f)
  rw [map_smul,ppavFlatTranslate_D]

private abbrev ppavTrivialFlatDeck : ppavIncidenceDeck M₀ :=
  ppavFlatCharacterDeck (fun _=>1) rfl (fun _ _=>by simp) (fun _=>rfl) (fun _=>rfl)

private theorem ppavTrivialFlatDeck_fixed (f:M₀) :
    (∀ L,ppavTrivialFlatDeck.T L f=f) ↔
    ∀ (L:LL) v,f.val (v+ppavZCoord L.val)=f.val v := by
  constructor
  · intro h L v
    have he:=congrArg (fun f:M₀=>f.val v) (h L)
    change 1*f.val (v+ppavZCoord L.val)=f.val v at he
    simpa only [one_mul] using he
  · intro h L
    apply Subtype.ext
    funext v
    change 1*f.val (v+ppavZCoord L.val)=f.val v
    rw [one_mul,h]

private theorem ppavFlatDeck_mean_boundary_two (A:ppavIncidenceDeck M₀)
    (b:Fin 3→ℂ) (hcomm:∀ i L f,A.T L (D 0 b i f)=D 0 b i (A.T L f))
    (w:Fin 3→M₀) (i k:Fin 3) :
    A.mean (ppavRectBoundary2 0 b w i k)=ppavRectBoundary2 0 b (fun i=>A.mean (w i)) i k := by
  unfold ppavRectBoundary2
  rw [map_sub,A.mean_comm (D 0 b i) (hcomm i),A.mean_comm (D 0 b k) (hcomm k)]

/-- Exactness on the rectangular cover descends to the full lattice using
the actual finite deck average in degree two. -/
private theorem ppavFlatDeck_exact_two (A:ppavIncidenceDeck M₀)
    (b:Fin 3→ℂ) (hcomm:∀ i L f,A.T L (D 0 b i f)=D 0 b i (A.T L f))
    (u:Fin 3→Fin 3→M₀) (hu:∀ i k L,A.T L (u i k)=u i k)
    (w:Fin 3→M₀) (hw:∀ i k,ppavRectBoundary2 0 b w i k=u i k) :
    ∃ w:Fin 3→M₀,(∀ i L,A.T L (w i)=w i) ∧
      ∀ i k,ppavRectBoundary2 0 b w i k=u i k := by
  refine ⟨fun i=>A.mean (w i),fun i L=>A.mean_fixed _ L,fun i k=>?_⟩
  rw [←ppavFlatDeck_mean_boundary_two A b hcomm,hw,(A.fixed_iff _).mpr (hu i k)]

private theorem ppavFlatDeck_exact_one (A:ppavIncidenceDeck M₀)
    (b:Fin 3→ℂ) (hcomm:∀ i L f,A.T L (D 0 b i f)=D 0 b i (A.T L f))
    (u:Fin 3→M₀) (hu:∀ i L,A.T L (u i)=u i)
    (w:M₀) (hw:∀ i,D 0 b i w=u i) :
    ∃ w:M₀,(∀ L,A.T L w=w) ∧ ∀ i,D 0 b i w=u i := by
  refine ⟨A.mean w,A.mean_fixed _,fun i=>?_⟩
  rw [←A.mean_comm (D 0 b i) (hcomm i),hw,(A.fixed_iff _).mpr (hu i)]

/-- Actual off-diagonal flat node weights have no nonzero cohomology in
degree one, with a primitive satisfying the full lattice condition. -/
private theorem ppavBFlatOffdiag_exact_one (r s:Fin 6) (hrs:r≠s)
    (u:Fin 3→M₀) (hc:∀ i k,D 0 (ppavBWeight r s) i (u k)=D 0 (ppavBWeight r s) k (u i))
    (hper:∀ i (L:LL) v,(u i).val (v+ppavZCoord L.val)=(u i).val v) :
    ∃ w:M₀,(∀ (L:LL) v,w.val (v+ppavZCoord L.val)=w.val v) ∧
      ∀ i,D 0 (ppavBWeight r s) i w=u i := by
  let b:=ppavBWeight r s
  obtain ⟨j,hj⟩:=ppavDistinctNodes_nonresonant r s hrs
  obtain ⟨m,hm⟩:=d5FlatCharacter_small (b j)
  let b':=ppavShiftWeight b j m
  have hb':‖b' j‖<3*Real.pi/2:=by
    change ‖ppavShiftWeight b j m j‖<_
    rw [ppavShiftWeight_self,add_comm]
    exact hm
  have hn':b' j≠0:=by change ppavShiftWeight b j m j≠0;rw [ppavShiftWeight_self];exact hj m
  obtain ⟨w,hw⟩:=ppavFixedChar_exact 0 b j m u
    (ppavFixedRect_flat_nonzero_exact 0 b' j rfl hb' hn'
      (fun i=>ppavFixedChar 0 j (-m) (u i)) (ppavFixedChar_closed 0 b j m u hc))
  obtain ⟨v,hv,he⟩:=ppavFlatDeck_exact_one ppavTrivialFlatDeck b
    (ppavFlatCharacterDeck_D _ rfl (fun _ _=>by simp) (fun _=>rfl) (fun _=>rfl) b)
    u (fun i=>(ppavTrivialFlatDeck_fixed (u i)).mpr (hper i)) w hw
  exact ⟨v,(ppavTrivialFlatDeck_fixed v).mp hv,he⟩

/-- The analogous genuine full-lattice vanishing for degree two. -/
private theorem ppavBFlatOffdiag_exact_two (r s:Fin 6) (hrs:r≠s)
    (u:Fin 3→Fin 3→M₀) (hd:∀ i,u i i=0) (ha:∀ i k,u i k= -u k i)
    (hc:ppavRectClosed2 0 (ppavBWeight r s) u)
    (hper:∀ i k (L:LL) v,(u i k).val (v+ppavZCoord L.val)=(u i k).val v) :
    ∃ w:Fin 3→M₀,(∀ i (L:LL) v,(w i).val (v+ppavZCoord L.val)=(w i).val v) ∧
      ∀ i k,ppavRectBoundary2 0 (ppavBWeight r s) w i k=u i k := by
  let b:=ppavBWeight r s
  obtain ⟨j,hj⟩:=ppavDistinctNodes_nonresonant r s hrs
  obtain ⟨w,hw⟩:=ppavFixedRect_nonresonant_exact_two 0 b j rfl hj u hd ha hc
  obtain ⟨v,hv,he⟩:=ppavFlatDeck_exact_two ppavTrivialFlatDeck b
    (ppavFlatCharacterDeck_D _ rfl (fun _ _=>by simp) (fun _=>rfl) (fun _=>rfl) b)
    u (fun i k=>(ppavTrivialFlatDeck_fixed (u i k)).mpr (hper i k)) w hw
  exact ⟨v,fun i=>(ppavTrivialFlatDeck_fixed (v i)).mp (hv i),he⟩

/-- A fixed coefficient's actual scalar mean is itself fixed under the
flat character action. -/
private theorem ppavFlatCharacter_mean (χ:LL→ℂ) (h0:χ 0=1)
    (ha:∀ L K,χ (L+K)=χ L*χ K)
    (hx:∀ a,χ (d5LatticeEvenX a)=1) (hy:∀ a,χ (d5LatticeEvenY a)=1)
    (f:M₀) (hf:∀ L,(ppavFlatCharacterDeck χ h0 ha hx hy).T L f=f) (L:LL) :
    χ L*ppavTraceMean 0 1 2 f=ppavTraceMean 0 1 2 f := by
  have h:=congrArg (ppavTraceMean 0 1 2) (hf L)
  change ppavTraceMean 0 1 2 (χ L • ppavTraceTranslate (ppavZCoord L.val) f)=_ at h
  rw [map_smul,ppavTraceMean_translate 0 1 2 (by decide) (by decide) (by decide)] at h
  exact h

private theorem ppavFlatCharacter_const_fixed (χ:LL→ℂ) (h0:χ 0=1)
    (ha:∀ L K,χ (L+K)=χ L*χ K)
    (hx:∀ a,χ (d5LatticeEvenX a)=1) (hy:∀ a,χ (d5LatticeEvenY a)=1)
    (f:M₀) (hf:∀ L,(ppavFlatCharacterDeck χ h0 ha hx hy).T L f=f) (L:LL) :
    (ppavFlatCharacterDeck χ h0 ha hx hy).T L (ppavTraceConst (ppavTraceMean 0 1 2 f))=
      ppavTraceConst (ppavTraceMean 0 1 2 f) := by
  apply Subtype.ext
  funext v
  change χ L*ppavTraceMean 0 1 2 f=ppavTraceMean 0 1 2 f
  exact ppavFlatCharacter_mean χ h0 ha hx hy f hf L

private theorem ppavFlatCharacter_mean_zero (χ:LL→ℂ) (h0:χ 0=1)
    (ha:∀ L K,χ (L+K)=χ L*χ K)
    (hx:∀ a,χ (d5LatticeEvenX a)=1) (hy:∀ a,χ (d5LatticeEvenY a)=1)
    (f:M₀) (hf:∀ L,(ppavFlatCharacterDeck χ h0 ha hx hy).T L f=f)
    (hn:∃ L,χ L≠1) : ppavTraceMean 0 1 2 f=0 := by
  obtain ⟨L,hL⟩:=hn
  have h:=ppavFlatCharacter_mean χ h0 ha hx hy f hf L
  have hz:(χ L-1)*ppavTraceMean 0 1 2 f=0:=by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hL)

/-- The zero-weight full-lattice degree-one class has its actual constant
representative. A nontrivial character forces this constant to vanish. -/
private theorem ppavFlatCharacter_const_rep_one (χ:LL→ℂ) (h0:χ 0=1)
    (ha:∀ L K,χ (L+K)=χ L*χ K)
    (hx:∀ a,χ (d5LatticeEvenX a)=1) (hy:∀ a,χ (d5LatticeEvenY a)=1)
    (u:Fin 3→M₀) (hc:∀ i k,D 0 0 i (u k)=D 0 0 k (u i))
    (hu:∀ i L,(ppavFlatCharacterDeck χ h0 ha hx hy).T L (u i)=u i) :
    ∃ w:M₀,(∀ L,(ppavFlatCharacterDeck χ h0 ha hx hy).T L w=w) ∧
      ∀ i,u i-D 0 0 i w=ppavTraceConst (ppavTraceMean 0 1 2 (u i)) := by
  obtain ⟨w,hw⟩:=ppavFlatConst_rep_one u hc
  let A:=ppavFlatCharacterDeck χ h0 ha hx hy
  refine ⟨A.mean w,A.mean_fixed _,fun i=>?_⟩
  have h:=congrArg A.mean (hw i)
  rw [map_sub,(A.fixed_iff _).mpr (hu i),
    A.mean_comm (D 0 0 i) (ppavFlatCharacterDeck_D χ h0 ha hx hy 0 i),
    (A.fixed_iff _).mpr (ppavFlatCharacter_const_fixed χ h0 ha hx hy (u i) (hu i))] at h
  exact h

/-- The same full-lattice constant computation in degree two. -/
private theorem ppavFlatCharacter_const_rep_two (χ:LL→ℂ) (h0:χ 0=1)
    (ha:∀ L K,χ (L+K)=χ L*χ K)
    (hx:∀ a,χ (d5LatticeEvenX a)=1) (hy:∀ a,χ (d5LatticeEvenY a)=1)
    (u:Fin 3→Fin 3→M₀) (hd:∀ i,u i i=0) (hs:∀ i k,u i k= -u k i) (hc:ppavRectClosed2 0 0 u)
    (hu:∀ i k L,(ppavFlatCharacterDeck χ h0 ha hx hy).T L (u i k)=u i k) :
    ∃ w:Fin 3→M₀,(∀ i L,(ppavFlatCharacterDeck χ h0 ha hx hy).T L (w i)=w i) ∧
      ∀ i k,u i k-ppavRectBoundary2 0 0 w i k=ppavTraceConst (ppavTraceMean 0 1 2 (u i k)) := by
  obtain ⟨w,hw⟩:=ppavFlatConst_rep_two u hd hs hc
  let A:=ppavFlatCharacterDeck χ h0 ha hx hy
  refine ⟨fun i=>A.mean (w i),fun i L=>A.mean_fixed _ L,fun i k=>?_⟩
  have h:=congrArg A.mean (hw i k)
  rw [map_sub,(A.fixed_iff _).mpr (hu i k),
    ppavFlatDeck_mean_boundary_two A 0 (ppavFlatCharacterDeck_D χ h0 ha hx hy 0),
    (A.fixed_iff _).mpr (ppavFlatCharacter_const_fixed χ h0 ha hx hy (u i k) (hu i k))] at h
  exact h

/-- The scalar (rank-one diagonal block) of the genuine full-lattice
rectangular complex. -/
private def ppavFlatScalarSection (f:PV→ℂ) (hs:ContDiff ℝ ∞ f)
    (he:∀ (L:LL) v,f (v+ppavZCoord L.val)=f v):M₀ :=
  ⟨f,hs,by
    constructor
    · intro a v
      simpa only [d5LatticeEvenX_shift] using he (d5LatticeEvenX a) v
    · intro a v
      simpa [d5LatticeEvenY_shift,d5AxisPhase] using he (d5LatticeEvenY a) v⟩

private theorem ppavFlatScalarSection_D (f:PV→ℂ) (hs:ContDiff ℝ ∞ f)
    (he:∀ (L:LL) v,f (v+ppavZCoord L.val)=f v) (a:Fin 3) (v:PV):
    (D 0 0 a (ppavFlatScalarSection f hs he)).val v=d5RectD a f v := by
  rw [ppavFixedRectD_apply]
  simp [ppavFlatScalarSection]

private theorem ppavFlatScalar_rep_one (u:Fin 3→PV→ℂ)
    (hs:∀ a,ContDiff ℝ ∞ (u a))
    (he:∀ a (L:LL) v,u a (v+ppavZCoord L.val)=u a v)
    (hc:∀ a b v,d5RectD a (u b) v=d5RectD b (u a) v) :
    ∃ w:PV→ℂ,ContDiff ℝ ∞ w ∧ (∀ (L:LL) v,w (v+ppavZCoord L.val)=w v) ∧
      ∀ a v,u a v-d5RectD a w v=
        ppavTraceMean 0 1 2 (ppavFlatScalarSection (u a) (hs a) (he a)) := by
  let f a:=ppavFlatScalarSection (u a) (hs a) (he a)
  have hf (a b:Fin 3):D 0 0 a (f b)=D 0 0 b (f a):=by
    apply Subtype.ext;funext v
    dsimp only [f]
    rw [ppavFlatScalarSection_D,ppavFlatScalarSection_D,hc]
  have hfix (a:Fin 3) (L:LL):ppavTrivialFlatDeck.T L (f a)=f a :=
    (ppavTrivialFlatDeck_fixed (f a)).mpr (he a) L
  obtain ⟨w,hw,hdiff⟩:=ppavFlatCharacter_const_rep_one (fun _=>1) rfl
    (fun _ _=>by simp) (fun _=>rfl) (fun _=>rfl) f hf hfix
  refine ⟨w.val,w.property.1,(ppavTrivialFlatDeck_fixed w).mp hw,fun a v=>?_⟩
  have h:=congrArg (fun x:M₀=>x.val v) (hdiff a)
  change u a v-(D 0 0 a w).val v=_
    at h
  rw [ppavFixedRectD_apply] at h
  simpa [ppavTraceConst,f] using h

private theorem ppavFlatScalar_rep_two (u:Fin 3→Fin 3→PV→ℂ)
    (hs:∀ a b,ContDiff ℝ ∞ (u a b))
    (he:∀ a b (L:LL) v,u a b (v+ppavZCoord L.val)=u a b v)
    (hd:∀ a v,u a a v=0) (ha:∀ a b v,u a b v= -u b a v)
    (hc:∀ a b c v,d5RectD a (u b c) v-d5RectD b (u a c) v+d5RectD c (u a b) v=0) :
    ∃ w:Fin 3→PV→ℂ,(∀ a,ContDiff ℝ ∞ (w a)) ∧
      (∀ a (L:LL) v,w a (v+ppavZCoord L.val)=w a v) ∧
      ∀ a b v,u a b v-(d5RectD a (w b) v-d5RectD b (w a) v)=
        ppavTraceMean 0 1 2 (ppavFlatScalarSection (u a b) (hs a b) (he a b)) := by
  let f a b:=ppavFlatScalarSection (u a b) (hs a b) (he a b)
  have hd' (a:Fin 3):f a a=0:=by apply Subtype.ext;funext v;exact hd a v
  have ha' (a b:Fin 3):f a b= -f b a:=by apply Subtype.ext;funext v;exact ha a b v
  have hf:ppavRectClosed2 0 0 f:=by
    intro a b c
    apply Subtype.ext;funext v
    change (D 0 0 a (f b c)).val v-(D 0 0 b (f a c)).val v+(D 0 0 c (f a b)).val v=0
    dsimp only [f]
    rw [ppavFlatScalarSection_D,ppavFlatScalarSection_D,ppavFlatScalarSection_D,hc]
  have hfix (a b:Fin 3) (L:LL):ppavTrivialFlatDeck.T L (f a b)=f a b :=
    (ppavTrivialFlatDeck_fixed (f a b)).mpr (he a b) L
  obtain ⟨w,hw,hdiff⟩:=ppavFlatCharacter_const_rep_two (fun _=>1) rfl
    (fun _ _=>by simp) (fun _=>rfl) (fun _=>rfl) f hd' ha' hf hfix
  refine ⟨fun a=>(w a).val,fun a=>(w a).property.1,
    fun a=>(ppavTrivialFlatDeck_fixed (w a)).mp (hw a),fun a b v=>?_⟩
  have h:=congrArg (fun x:M₀=>x.val v) (hdiff a b)
  change u a b v-((D 0 0 a (w b)).val v-(D 0 0 b (w a)).val v)=_ at h
  rw [ppavFixedRectD_apply,ppavFixedRectD_apply] at h
  simpa [ppavTraceConst,f] using h

end
end TruthMines.Results.WeakSemiregularityObstruction
