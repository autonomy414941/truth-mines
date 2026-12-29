module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Genuine incidence moment representatives

The Hermitian adjoint of an actual incident row yields its negative
active-axis representative, with a strictly positive integrated trace.
The original inverse metric makes the raw representative depend on the
same active coordinate as the actual row. This supplies the normalized
trace representatives for both symmetric mixed exactness and the
off-diagonal middle cohomology classes.
-/

@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex MeasureTheory intervalIntegral
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section

local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M" => ppavFixedRectSections
local notation "D" => ppavFixedRectD

private theorem ppavFlatMean_re_nonneg (f:ℝ×ℝ→ℂ) (hf:ContDiff ℝ ∞ f)
    (h:∀ x,0≤(f x).re) : 0≤(d5FlatScalarMean f).re := by
  have hC (y:ℝ):0≤(d5AxisCoeff f 0 y).re:=by
    have he:d5AxisCoeff f 0 y=∫ x in (0:ℝ)..1,f (x,y):=by simp [d5AxisCoeff,d5AxisPhase]
    rw [he]
    have hI:IntervalIntegrable (fun x:ℝ=>f (x,y)) volume 0 1:=
      (hf.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hR:(∫ x in (0:ℝ)..1,f (x,y)).re=∫ x in (0:ℝ)..1,(f (x,y)).re :=
      (intervalIntegral.intervalIntegral_re hI).symm
    rw [hR]
    exact intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun x=>h (x,y))
  unfold d5FlatScalarMean
  have hR:(∫ y in (0:ℝ)..1,d5AxisCoeff f 0 y).re=∫ y in (0:ℝ)..1,(d5AxisCoeff f 0 y).re :=
    (intervalIntegral.intervalIntegral_re ((d5AxisCoeff_smooth hf 0).continuous.intervalIntegrable (0:ℝ) 1)).symm
  rw [hR]
  exact intervalIntegral.integral_nonneg_of_forall (by norm_num) hC

private theorem ppavFlatMean_re_pos (f:ℝ×ℝ→ℂ) (hf:ContDiff ℝ ∞ f)
    (h:∀ x,0≤(f x).re) (h0:0<(f (0,0)).re) : 0<(d5FlatScalarMean f).re := by
  have hC (y:ℝ):0≤(d5AxisCoeff f 0 y).re:=by
    have he:d5AxisCoeff f 0 y=∫ x in (0:ℝ)..1,f (x,y):=by simp [d5AxisCoeff,d5AxisPhase]
    rw [he]
    have hI:IntervalIntegrable (fun x:ℝ=>f (x,y)) volume 0 1:=
      (hf.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hR:(∫ x in (0:ℝ)..1,f (x,y)).re=∫ x in (0:ℝ)..1,(f (x,y)).re :=
      (intervalIntegral.intervalIntegral_re hI).symm
    rw [hR]
    exact intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun x=>h (x,y))
  have hC0:0<(d5AxisCoeff f 0 0).re:=by
    have he:d5AxisCoeff f 0 0=∫ x in (0:ℝ)..1,f (x,0):=by simp [d5AxisCoeff,d5AxisPhase]
    rw [he]
    have hc:Continuous (fun x:ℝ=>f (x,0)):=hf.continuous.comp (continuous_id.prodMk continuous_const)
    have hR:(∫ x in (0:ℝ)..1,f (x,0)).re=∫ x in (0:ℝ)..1,(f (x,0)).re :=
      (intervalIntegral.intervalIntegral_re (hc.intervalIntegrable (0:ℝ) 1)).symm
    rw [hR]
    exact intervalIntegral.integral_pos (by norm_num) (Complex.continuous_re.comp hc).continuousOn
      (fun x _=>h (x,0)) ⟨0,by simp,h0⟩
  unfold d5FlatScalarMean
  have hc:Continuous (d5AxisCoeff f 0):=(d5AxisCoeff_smooth hf 0).continuous
  have hR:(∫ y in (0:ℝ)..1,d5AxisCoeff f 0 y).re=∫ y in (0:ℝ)..1,(d5AxisCoeff f 0 y).re :=
    (intervalIntegral.intervalIntegral_re (hc.intervalIntegrable (0:ℝ) 1)).symm
  rw [hR]
  exact intervalIntegral.integral_pos (by norm_num) (Complex.continuous_re.comp hc).continuousOn
    (fun y _=>hC y) ⟨0,by simp,hC0⟩

private theorem ppavTraceMean_re_nonneg (j k l:Fin 3) (f:M 0)
    (h:∀ v,0≤(f.val v).re) : 0≤(ppavTraceMean j k l f).re := by
  have hP (a:Fin 3) (g:M 0) (hg:∀ v,0≤(g.val v).re) (v:PV):
      0≤((ppavFixedRectP 0 a rfl g).val v).re:=
    ppavFlatMean_re_nonneg _ (d5RectFlatSlice_smooth (f:=ppavRectLift g) (p:=0) g.property.1 a v)
      (fun q=>hg (d5AxisInsert a v q))
  exact hP j _ (hP l _ (hP k f h)) 0

private theorem ppavTraceMean_re_pos_at (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (f:M 0) (h:∀ v,0≤(f.val v).re) (v:PV) (hv:0<(f.val v).re) :
    0<(ppavTraceMean j k l f).re := by
  let g:=ppavTraceTranslate v f
  have hg (w:PV):0≤(g.val w).re:=h (w+v)
  have hg0:0<(g.val 0).re:=by change 0<(f.val (0+v)).re;simpa using hv
  have hP (a:Fin 3) (g:M 0) (hg:∀ v,0≤(g.val v).re) (v:PV):
      0≤((ppavFixedRectP 0 a rfl g).val v).re:=
    ppavFlatMean_re_nonneg _ (d5RectFlatSlice_smooth (f:=ppavRectLift g) (p:=0) g.property.1 a v)
      (fun q=>hg (d5AxisInsert a v q))
  have hP0 (a:Fin 3) (g:M 0) (hg:∀ v,0≤(g.val v).re) (hg0:0<(g.val 0).re):
      0<((ppavFixedRectP 0 a rfl g).val 0).re:=by
    apply ppavFlatMean_re_pos _
      (d5RectFlatSlice_smooth (f:=ppavRectLift g) (p:=0) g.property.1 a 0) (fun q=>hg (d5AxisInsert a 0 q))
    have he:d5AxisInsert a (0:PV) (0,0)=0:=by
      funext i
      by_cases hi:i=a <;> simp [d5AxisInsert_apply,hi]
    change 0<(g.val (d5AxisInsert a 0 (0,0))).re
    rwa [he]
  rw [←ppavTraceMean_translate j k l hjk hjl hkl v f]
  exact hP0 j _ (hP l _ (hP k g hg)) (hP0 l _ (hP k g hg) (hP0 k g hg hg0))

private theorem ppavTraceConjProduct_re (d:Fin 3→ℤ) (f:M d) (v:PV) :
    ((ppavTraceProduct d (ppavRectConj d f) f).val v).re=‖f.val v‖^2 := by
  change (conj (f.val v)*f.val v).re=_
  rw [mul_comm,Complex.mul_conj,←Complex.sq_norm]
  rfl

private theorem ppavIncidenceConjTrace_nonneg (d:Fin 3→ℤ) (j k l:Fin 3) (f:M d) :
    0≤(ppavIncidenceTrace d j k l f (ppavRectConj d f)).re := by
  change 0≤(ppavTraceMean j k l (ppavTraceProduct d (ppavRectConj d f) f)).re
  exact ppavTraceMean_re_nonneg j k l _ (fun v=>by rw [ppavTraceConjProduct_re];positivity)

private theorem ppavIncidenceConjTrace_pos (d:Fin 3→ℤ) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (f:M d) (v:PV) (hv:f.val v≠0) :
    0<(ppavIncidenceTrace d j k l f (ppavRectConj d f)).re := by
  change 0<(ppavTraceMean j k l (ppavTraceProduct d (ppavRectConj d f) f)).re
  apply ppavTraceMean_re_pos_at j k l hjk hjl hkl _ (fun v=>by rw [ppavTraceConjProduct_re];positivity) v
  rw [ppavTraceConjProduct_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

private def ppavIncidenceRawAdjoint (r:Fin 6) (i:Fin 10) (v:PV) : ℂ :=
  (ppavNegativeGauge r i v)⁻¹*conj (ppavGNormalized r i v)

private theorem ppavIncidenceRawAdjoint_formula (r:Fin 6) (i:Fin 10) (v:PV) :
    ppavIncidenceRawAdjoint r i v=(ppavD10DiagReal v i:ℂ)*conj (ppavG0 v r i) := by
  have hh:=congrArg conj (ppavNegativeGauge_eq_conj r i v)
  simp only [map_mul,map_inv₀,Complex.conj_conj,Complex.conj_ofReal] at hh
  have hD:(ppavD10DiagReal v i:ℂ)≠0:=by exact_mod_cast (ppavD10DiagReal_pos v i).ne'
  unfold ppavIncidenceRawAdjoint
  rw [←ppavGNormalized_product r i v,map_mul,hh]
  unfold ppavNegativeGauge
  field_simp [d5RectGauge_ne,d5FlatNodeGauge_nonzero,hD]

private theorem ppavIncidenceRawAdjoint_smooth (r:Fin 6) (i:Fin 10) :
    ContDiff ℝ ∞ (ppavIncidenceRawAdjoint r i) :=
  ((ppavNegativeGauge_smooth r i).inv (ppavNegativeGauge_ne r i)).mul
    (Complex.conjCLE.contDiff.comp (ppavGNormalized_regular r i).1)

private theorem ppavIncidenceG_active (r:Fin 6) (i:Fin 10) (v w:PV)
    (h:v (d5ProbeDir (d5BlockLabel i))=w (d5ProbeDir (d5BlockLabel i))) :
    ppavG0 v r i=ppavG0 w r i := by
  have he (x:PV):ppavG0 x r i=ppavG0 (Pi.single (d5ProbeDir (d5BlockLabel i)) (x (d5ProbeDir (d5BlockLabel i)))) r i := by
    fin_cases r <;> fin_cases i <;> rfl
  rw [he v,he w,h]

private theorem ppavIncidenceRawAdjoint_active (r:Fin 6) (i:Fin 10) (v w:PV)
    (h:v (d5ProbeDir (d5BlockLabel i))=w (d5ProbeDir (d5BlockLabel i))) :
    ppavIncidenceRawAdjoint r i v=ppavIncidenceRawAdjoint r i w := by
  rw [ppavIncidenceRawAdjoint_formula,ppavIncidenceRawAdjoint_formula,ppavIncidenceG_active r i v w h,
    ppavD10DiagReal_rect,ppavD10DiagReal_rect]
  simp only [d5RectY,h]

private theorem ppavRectD_inactive (f:PV→ℂ) (hf:ContDiff ℝ ∞ f) (j a:Fin 3) (ha:a≠j)
    (h:∀ v w,v j=w j→f v=f w) (v:PV) : d5RectD a f v=0 := by
  let P:PV→L[ℝ]ℂ:=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j
  let I:ℂ→L[ℝ]PV:=ContinuousLinearMap.single (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j
  let F:=f∘I
  have hF:ContDiff ℝ ∞ F:=hf.comp I.contDiff
  have he:f=F∘P:=by
    funext v
    apply h
    simp [P,I,ContinuousLinearMap.single_apply]
  rw [he]
  unfold d5RectD
  rw [fderiv_comp v (hF.differentiable (by simp) (P v)) P.differentiableAt,
    ContinuousLinearMap.fderiv]
  simp [P,Ne.symm ha]

private theorem ppavIncidenceRawAdjoint_inactive (r:Fin 6) (i:Fin 10) (a:Fin 3)
    (ha:a≠d5ProbeDir (d5BlockLabel i)) (v:PV) :
    d5RectD a (ppavIncidenceRawAdjoint r i) v=0 :=
  ppavRectD_inactive _ (ppavIncidenceRawAdjoint_smooth r i) _ _ ha (ppavIncidenceRawAdjoint_active r i) v

private theorem ppavIncidenceConj_closed_transverse (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n)
    (a:Fin 3) (ha:a≠d5ProbeDir n) :
    D (-(d5RectBlockDegree n)) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a
      (ppavRectConj (d5RectBlockDegree n) (ppavGBlock r n i hi))=0 := by
  let f:=ppavIncidenceRawAdjoint r i
  have he:(fun v=>ppavNegativeGauge r i v*f v)=
      fun v=>conj (ppavGNormalized r i v):=by
    funext v
    change ppavNegativeGauge r i v*((ppavNegativeGauge r i v)⁻¹*conj (ppavGNormalized r i v))=_
    rw [←mul_assoc,mul_inv_cancel₀ (ppavNegativeGauge_ne r i v),one_mul]
  apply Subtype.ext
  funext v
  have h:=d5RectD_mul a ((ppavNegativeGauge_smooth r i).differentiable (by simp) v)
    ((ppavIncidenceRawAdjoint_smooth r i).differentiable (by simp) v)
  rw [he,ppavNegativeGauge_D,ppavIncidenceRawAdjoint_inactive r i a (by simpa only [hi] using ha),
    ppavNegativeDegrees_eq,ppavNegativeShift_eq,hi] at h
  change d5RectD a (fun v=>conj (ppavGNormalized r i v)) v+
    (2*(Real.pi:ℂ)*((-(d5RectBlockDegree n)) a:ℂ)*(d5RectY v a:ℂ)-
     d5BlockWeight n a (d5NodePointB r))*conj (ppavGNormalized r i v)=0
  have he' := congrFun he v
  simp only [Pi.neg_apply] at h
  rw [←he']
  linear_combination h


private def ppavIncidenceNormConst4 (r n:Fin 6) : ℂ :=
  ppavIncidenceNegative4_moment r n (ppavRectConj _
    (ppavGBlock r n (d5RowStart n) (d5RowStart_label n)))

private def ppavIncidenceNormConst2 (r n:Fin 6) (hd:d5RectDegree n=2) : ℂ :=
  ppavIncidenceNegative2_moment r n hd (ppavRectConjPair _
    (ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
      ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)))

private theorem ppavIncidenceNormConst4_pos (r n:Fin 6) (hn:n=r∨n=d5NodeNext r) :
    0<(ppavIncidenceNormConst4 r n).re := by
  let j:=d5ProbeDir n
  let k:=j+1
  let l:=j+2
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  obtain ⟨v,hv⟩:=d5G0_incident_row_nonzero r n hn
  have hg:ppavGNormalized r (d5RowStart n) v≠0:=by
    intro hh
    have h:=ppavGNormalized_product r (d5RowStart n) v
    rw [hh,mul_zero] at h
    exact hv h.symm
  exact ppavIncidenceConjTrace_pos _ j k l hjk hjl hkl _ v hg

private theorem ppavIncidenceNormConst2_pos (r n:Fin 6) (hd:d5RectDegree n=2)
    (hn:n=r∨n=d5NodeNext r) : 0<(ppavIncidenceNormConst2 r n hd).re := by
  let d:=d5RectBlockDegree n
  let j:=d5ProbeDir n
  let k:=j+1
  let l:=j+2
  let f:=ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0)
  let g:=ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  obtain ⟨v,hv⟩:=d5G0_incident_row_nonzero r n hn
  have hf:f.val v≠0:=by
    intro hh
    have h:=ppavGNormalized_product r (d5RowStart n) v
    change ppavGNormalized r (d5RowStart n) v=0 at hh
    rw [hh,mul_zero] at h
    exact hv h.symm
  have h₁:=ppavIncidenceConjTrace_pos d j k l hjk hjl hkl f v hf
  have h₂:=ppavIncidenceConjTrace_nonneg d j k l g
  change 0<(ppavIncidenceTrace d j k l f (ppavRectConj d f)+
    ppavIncidenceTrace d j k l g (ppavRectConj d g)).re
  rw [Complex.add_re]
  exact add_pos_of_pos_of_nonneg h₁ h₂

private theorem ppavIncidenceNormConst4_ne (r n:Fin 6) (hn:n=r∨n=d5NodeNext r) :
    ppavIncidenceNormConst4 r n≠0:=by
  intro h
  have hp:=ppavIncidenceNormConst4_pos r n hn
  rw [h,Complex.zero_re] at hp
  exact (lt_irrefl _ hp)

private theorem ppavIncidenceNormConst2_ne (r n:Fin 6) (hd:d5RectDegree n=2)
    (hn:n=r∨n=d5NodeNext r) : ppavIncidenceNormConst2 r n hd≠0:=by
  intro h
  have hp:=ppavIncidenceNormConst2_pos r n hd hn
  rw [h,Complex.zero_re] at hp
  exact (lt_irrefl _ hp)

private def ppavIncidenceNegative4Representative (r n:Fin 6) : M (-(d5RectBlockDegree n)) :=
  (ppavIncidenceNormConst4 r n)⁻¹ • ppavRectConj _ (ppavGBlock r n (d5RowStart n) (d5RowStart_label n))

private def ppavIncidenceNegative2Representative (r n:Fin 6) (hd:d5RectDegree n=2) :
    M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n)) :=
  (ppavIncidenceNormConst2 r n hd)⁻¹ • ppavRectConjPair _
    (ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
      ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))

/-- The actual normalized Hermitian-adjoint row gives every desired
negative moment: this unit representative is deck-fixed and closed
along both genuine transverse directions. -/
private theorem ppavIncidenceNegative4Representative_spec (r n:Fin 6) (hd:d5RectDegree n=4)
    (hn:n=r∨n=d5NodeNext r) :
    let S:=ppavIncidenceNegative4Representative r n
    (ppavIncidenceNegative4 n (d5NodePointB r) hd).mean S=S ∧
    (∀ a,a≠d5ProbeDir n→D (-(d5RectBlockDegree n)) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a S=0) ∧
    ppavIncidenceNegative4_moment r n S=1 := by
  dsimp only
  let d:=d5RectBlockDegree n
  let p:=d5NodePointB r
  let G:=ppavGBlock r n (d5RowStart n) (d5RowStart_label n)
  let A:=ppavIncidencePositive4 n p hd
  let B:=ppavIncidenceNegative4 n p hd
  have hG:A.mean G=G:=by
    have h:=ppavIncidencePositive4_mean_value n p hd (ppavRectLiftGerm d p G)
    rw [ppavGBlock4_fixed r n hd,ppavRectLiftGerm_value] at h
    exact h.symm
  have hS:B.mean (ppavRectConj d G)=ppavRectConj d G:=by
    apply (B.fixed_iff _).mpr
    intro L
    change ppavRectConj d (A.T L (ppavRectConjBackMap d (ppavRectConj d G)))=_
    rw [ppavRectConjBackMap_left,(A.fixed_iff G).mp hG]
  refine ⟨?_,?_,?_⟩
  · change B.mean ((ppavIncidenceNormConst4 r n)⁻¹ • ppavRectConj d G)=_
    rw [map_smul,hS]
    rfl
  · intro a ha
    change D _ _ a ((ppavIncidenceNormConst4 r n)⁻¹ • ppavRectConj d G)=0
    rw [map_smul,ppavIncidenceConj_closed_transverse r n _ (d5RowStart_label n) a ha,smul_zero]
  · change ppavIncidenceNegative4_moment r n ((ppavIncidenceNormConst4 r n)⁻¹ • ppavRectConj d G)=1
    rw [map_smul]
    exact inv_mul_cancel₀ (ppavIncidenceNormConst4_ne r n hn)

private theorem ppavIncidenceNegative2Representative_spec (r n:Fin 6) (hd:d5RectDegree n=2)
    (hn:n=r∨n=d5NodeNext r) :
    let S:=ppavIncidenceNegative2Representative r n hd
    (ppavIncidenceNegative2 n (d5NodePointB r) hd).mean S=S ∧
    (∀ a,a≠d5ProbeDir n→d5PairMap (D (-(d5RectBlockDegree n))
      (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a) S=0) ∧
    ppavIncidenceNegative2_moment r n hd S=1 := by
  dsimp only
  let d:=d5RectBlockDegree n
  let p:=d5NodePointB r
  let G:=(ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
    ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))
  let A:=ppavIncidencePositive2 n p hd
  let B:=ppavIncidenceNegative2 n p hd
  have hG:A.mean G=G:=by
    have h:=ppavIncidencePositive2_mean_value n p hd (ppavRectPairLift n p G)
    have he:d5GaussianDeckMean (d5RectHalfScalar p) (fun L=>d5RectPairDeck n L p) (ppavRectPairLift n p G)=
        ppavRectPairLift n p G:=ppavGBlock2_fixed r n hd
    rw [he,ppavRectPairLift_value] at h
    exact h.symm
  have hS:B.mean (ppavRectConjPair d G)=ppavRectConjPair d G:=by
    apply (B.fixed_iff _).mpr
    intro L
    change ppavRectConjPair d (A.T L (ppavRectConjBackPair d (ppavRectConjPair d G)))=_
    have he:ppavRectConjBackPair d (ppavRectConjPair d G)=G:=
      Prod.ext (ppavRectConjBackMap_left d G.1) (ppavRectConjBackMap_left d G.2)
    rw [he,(A.fixed_iff G).mp hG]
  refine ⟨?_,?_,?_⟩
  · change B.mean ((ppavIncidenceNormConst2 r n hd)⁻¹ • ppavRectConjPair d G)=_
    rw [map_smul,hS]
    rfl
  · intro a ha
    change d5PairMap (D _ _ a) ((ppavIncidenceNormConst2 r n hd)⁻¹ • ppavRectConjPair d G)=0
    rw [map_smul]
    have h:d5PairMap (D (-(d5RectBlockDegree n)) (-(fun j=>d5BlockWeight n j p)) a)
      (ppavRectConjPair d G)=0:=
      Prod.ext (ppavIncidenceConj_closed_transverse r n _ (d5RowPairIndex_label n hd 0) a ha)
        (ppavIncidenceConj_closed_transverse r n _ (d5RowPairIndex_label n hd 1) a ha)
    rw [h,smul_zero]
  · change ppavIncidenceNegative2_moment r n hd ((ppavIncidenceNormConst2 r n hd)⁻¹ • ppavRectConjPair d G)=1
    rw [map_smul]
    exact inv_mul_cancel₀ (ppavIncidenceNormConst2_ne r n hd hn)

end
end TruthMines.Results.WeakSemiregularityObstruction
