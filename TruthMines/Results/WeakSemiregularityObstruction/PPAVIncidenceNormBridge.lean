module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidencePositiveRaw
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Normalized block extraction and reconstruction

This is the actual coordinate transformation between the rectangular
complex with its original gauge and the primal/dual matrix complexes.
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

private abbrev ppavPosDeck (F:PV→MidMat 6 10):Prop :=
  ∀ v:PV,∀ L:LL,F (v+ppavZCoord L.val)*ppavJE10 L v=ppavJ6 L*F v

private abbrev ppavNegDeck (F:PV→MidMat 10 6):Prop :=
  ∀ v:PV,∀ L:LL,F (v+ppavZCoord L.val)*ppavJ6 L=ppavJE10 L v*F v

private def ppavPosNorm (F:PV→MidMat 6 10) (r:Fin 6) (i:Fin 10) (v:PV):ℂ :=
  (ppavNegativeGauge r i v)⁻¹*F v r i

private theorem ppavPosNorm_reconstruct (F:PV→MidMat 6 10):
    ppavPositiveRaw (ppavPosNorm F)=F :=by
  funext v
  ext r i
  change ppavNegativeGauge r i v*((ppavNegativeGauge r i v)⁻¹*F v r i)=_
  rw [←mul_assoc,mul_inv_cancel₀ (ppavNegativeGauge_ne r i v),one_mul]

private theorem ppavPosNorm_smooth (F:PV→MidMat 6 10) (hF:ppavMidSmooth F) (r:Fin 6) (i:Fin 10):
    ContDiff ℝ ∞ (ppavPosNorm F r i) :=
  ((ppavNegativeGauge_smooth r i).inv (ppavNegativeGauge_ne r i)).mul (hF r i)

private theorem ppavPosNorm_row (F:PV→MidMat 6 10) (hF:ppavPosDeck F) (r:Fin 6):
    d5CentralDualRow (d5NodePointB r) (ppavPositiveRawRow (ppavPosNorm F) r) :=by
  intro l v
  let v' := v+ppavZCoord l.val
  let p:=d5NodePointB r
  let χ := Complex.exp (-2*(Real.pi:ℂ)*Complex.I*∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))
  let k := Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r l)
  let lam := d5FlatNodeGauge r p
  have hrow : (F v' r) ᵥ* ppavJE10 l v=k • F v r := by
    funext a
    change (F (v+ppavZCoord l.val)*ppavJE10 l v) r a=_
    rw [hF v l,ppavJ6,Matrix.diagonal_mul]
    rfl
  have hfac := d5FlatNodeGauge_factor r p v l
  have hkn : k≠0:=Complex.exp_ne_zero _
  have hlam : ∀ v,lam v≠0:=d5FlatNodeGauge_nonzero r p
  have hexp : Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(∑ i:Fin 3,p i*(ppavLatticeS l i:ℂ))+
      2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r l)=χ*k⁻¹ := by
    unfold χ k
    rw [←Complex.exp_neg,←Complex.exp_add]
    congr 1
    ring
  rw [hexp] at hfac
  have hscalar : (lam v')⁻¹*k=χ*(lam v)⁻¹ := by
    change lam v'*(χ*k⁻¹)=lam v at hfac
    field_simp [hlam,hkn] at hfac ⊢
    linear_combination -hfac
  unfold ppavPositiveRawRow
  rw [ppavPosNorm_reconstruct]
  change ((lam v')⁻¹ • F v' r) ᵥ*ppavJE10 l v=χ • ((lam v)⁻¹ • F v r)
  rw [Matrix.smul_vecMul,hrow,smul_smul,hscalar,smul_smul]

private theorem ppavPosNorm_periods (F:PV→MidMat 6 10) (hF:ppavPosDeck F) (r:Fin 6) (i:Fin 10):
    d5RectPeriods (d5RectBlockDegree (d5BlockLabel i)) (ppavPosNorm F r i) :=by
  have h:=ppavPosNorm_row F hF r
  constructor
  · intro j v
    rw [←ppavPositiveRawRow_rep (ppavPosNorm F) r _ i,
      d5RectRepresentative_real_shift h,ppavPositiveRawRow_rep]
  · intro j v
    rw [←ppavPositiveRawRow_rep (ppavPosNorm F) r _ i,
      d5RectRepresentative_imag_shift h,ppavPositiveRawRow_rep]
    by_cases h:j=d5ProbeDir (d5BlockLabel i)
    · simp [d5RectBlockDegree,h]
    · simp [d5RectBlockDegree,h,d5AxisPhase]

private theorem ppavPosNorm_D (F:PV→MidMat 6 10) (hF:ppavMidSmooth F)
    (r:Fin 6) (i:Fin 10) (a:Fin 3) (v:PV):
    d5RectD a (ppavPosNorm F r i) v+
      (2*(Real.pi:ℂ)*(d5RectBlockDegree (d5BlockLabel i) a:ℂ)*(d5RectY v a:ℂ)+
        d5BlockWeight (d5BlockLabel i) a (d5NodePointB r))*ppavPosNorm F r i v=
      (ppavNegativeGauge r i v)⁻¹*ppavRectMatrixD a F v r i :=by
  have hd:=ppavPositiveRaw_D (ppavPosNorm F) (ppavPosNorm_smooth F hF) r i a v
  rw [ppavPosNorm_reconstruct] at hd
  rw [hd,←mul_assoc,inv_mul_cancel₀ (ppavNegativeGauge_ne r i v),one_mul]

private def ppavPosBlock (F:PV→MidMat 6 10) (hS:ppavMidSmooth F) (hE:ppavPosDeck F)
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n):M (d5RectBlockDegree n) :=
  ⟨ppavPosNorm F r i,ppavPosNorm_smooth F hS r i,hi ▸ ppavPosNorm_periods F hE r i⟩

private def ppavNegBlock (F:PV→MidMat 10 6) (hS:ppavMidSmooth F) (hE:ppavNegDeck F)
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n):M (-(d5RectBlockDegree n)) :=
  ⟨ppavNegativeNormalized F r i,ppavNegativeNormalized_smooth F hS r i,by
    rw [←hi,←ppavNegativeDegrees_eq];exact ppavNegativeNormalized_periods F hE r i⟩

private theorem ppavPosBlock_D (F:PV→MidMat 6 10) (hS:ppavMidSmooth F) (hE:ppavPosDeck F)
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) (a:Fin 3) (v:PV):
    (D (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) a
      (ppavPosBlock F hS hE r n i hi)).val v=
      (ppavNegativeGauge r i v)⁻¹*ppavRectMatrixD a F v r i :=by
  rw [ppavFixedRectD_apply]
  change d5RectD a (ppavPosNorm F r i) v+_ *ppavPosNorm F r i v=_
  rw [←hi,ppavPosNorm_D F hS]

private theorem ppavNegBlock_D (F:PV→MidMat 10 6) (hS:ppavMidSmooth F) (hE:ppavNegDeck F)
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) (a:Fin 3) (v:PV):
    (D (-(d5RectBlockDegree n)) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a
      (ppavNegBlock F hS hE r n i hi)).val v=
      ppavNegativeGauge r i v*ppavRectMatrixD a F v i r :=by
  rw [ppavFixedRectD_apply]
  have h:=ppavNegativeNormalized_D F r i a v ((hS i r).differentiable (by simp) v)
  rw [ppavNegativeDegrees_eq,ppavNegativeShift_eq,hi] at h
  exact h

private theorem ppavPosBlock4_fixed (F:PV→MidMat 6 10) (hS:ppavMidSmooth F) (hE:ppavPosDeck F)
    (r n:Fin 6) (hd:d5RectDegree n=4):
    (ppavIncidencePositive4 n (d5NodePointB r) hd).mean
      (ppavPosBlock F hS hE r n (d5RowStart n) (d5RowStart_label n))=
      ppavPosBlock F hS hE r n (d5RowStart n) (d5RowStart_label n) :=by
  apply ((ppavIncidencePositive4 n (d5NodePointB r) hd).fixed_iff _).mpr
  intro L
  rw [ppavIncidencePositive4_T]
  apply Subtype.ext;funext v
  rw [ppavRectScalarDeck_value]
  have h:=d5CentralRow_block1_deck _ _ (ppavPosNorm_row F hE r) n hd L v
  simpa only [ppavPositiveRawRow_rep] using h

private theorem ppavNegBlock4_fixed (F:PV→MidMat 10 6) (hS:ppavMidSmooth F) (hE:ppavNegDeck F)
    (r n:Fin 6) (hd:d5RectDegree n=4):
    (ppavIncidenceNegative4 n (d5NodePointB r) hd).mean
      (ppavNegBlock F hS hE r n (d5RowStart n) (d5RowStart_label n))=
      ppavNegBlock F hS hE r n (d5RowStart n) (d5RowStart_label n) :=by
  apply ((ppavIncidenceNegative4 n (d5NodePointB r) hd).fixed_iff _).mpr
  intro L
  rw [ppavIncidenceNegative4_T]
  apply Subtype.ext;funext v
  rw [ppavRectNegativeScalarDeck_value]
  have h:=d5CentralRow_block1_deck _ _ (ppavMetricDualRow_deck F hE r (d5NodePointB r)) n hd L v
  simp_rw [←show ∀ w,conj (ppavNegativeNormalized F r (d5RowStart n) w)=
      d5RectRepresentative (d5NodePointB r) (ppavMetricDualRow F r (d5NodePointB r)) w (d5RowStart n) from
        fun w=>by rw [ppavNegativeNormalized_eq_dual,Complex.conj_conj]] at h
  have hh:=congrArg conj h
  simpa only [map_mul,Complex.conj_conj] using hh

private def ppavPosPair (F:PV→MidMat 6 10) (hS:ppavMidSmooth F) (hE:ppavPosDeck F)
    (r n:Fin 6) (hd:d5RectDegree n=2):M (d5RectBlockDegree n)×M (d5RectBlockDegree n) :=
  (ppavPosBlock F hS hE r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
   ppavPosBlock F hS hE r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))

private def ppavNegPair (F:PV→MidMat 10 6) (hS:ppavMidSmooth F) (hE:ppavNegDeck F)
    (r n:Fin 6) (hd:d5RectDegree n=2):M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n)) :=
  (ppavNegBlock F hS hE r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
   ppavNegBlock F hS hE r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))

private theorem ppavPosBlock2_fixed (F:PV→MidMat 6 10) (hS:ppavMidSmooth F) (hE:ppavPosDeck F)
    (r n:Fin 6) (hd:d5RectDegree n=2):
    (ppavIncidencePositive2 n (d5NodePointB r) hd).mean (ppavPosPair F hS hE r n hd)=
      ppavPosPair F hS hE r n hd :=by
  apply ((ppavIncidencePositive2 n (d5NodePointB r) hd).fixed_iff _).mpr
  intro L
  rw [ppavIncidencePositive2_T]
  have h(v:PV):=d5CentralRow_block2_deck _ _ (ppavPosNorm_row F hE r) n hd L v
  simp_rw [ppavPositiveRawRow_rep] at h
  by_cases hs:ppavLatticeS L (d5ProbeDir n)%2=0
  · simp only [hs,ite_true] at h ⊢
    apply Prod.ext <;> apply Subtype.ext <;> funext v
    · rw [ppavRectScalarDeck_value];exact congrArg Prod.fst (h v)
    · change (-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))*
        (ppavRectScalarDeck n _ L (ppavPosPair F hS hE r n hd).2).val v=_
      rw [ppavRectScalarDeck_value];exact congrArg Prod.snd (h v)
  · simp only [hs,ite_false] at h ⊢
    apply Prod.ext <;> apply Subtype.ext <;> funext v
    · change (-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))*
        (ppavRectScalarDeck n _ L (ppavPosPair F hS hE r n hd).2).val v=_
      rw [ppavRectScalarDeck_value];exact congrArg Prod.fst (h v)
    · rw [ppavRectScalarDeck_value];exact congrArg Prod.snd (h v)

private theorem ppavNegBlock2_fixed (F:PV→MidMat 10 6) (hS:ppavMidSmooth F) (hE:ppavNegDeck F)
    (r n:Fin 6) (hd:d5RectDegree n=2):
    (ppavIncidenceNegative2 n (d5NodePointB r) hd).mean (ppavNegPair F hS hE r n hd)=
      ppavNegPair F hS hE r n hd :=by
  apply ((ppavIncidenceNegative2 n (d5NodePointB r) hd).fixed_iff _).mpr
  intro L
  rw [ppavIncidenceNegative2_T]
  have h(v:PV):=d5CentralRow_block2_deck _ _
    (ppavMetricDualRow_deck F hE r (d5NodePointB r)) n hd L v
  have he (i:Fin 2) (v:PV):
      d5RectRepresentative (d5NodePointB r) (ppavMetricDualRow F r (d5NodePointB r)) v
        (d5RowPairIndex n i)=conj (ppavNegativeNormalized F r (d5RowPairIndex n i) v):=by
    rw [ppavNegativeNormalized_eq_dual,Complex.conj_conj]
  simp_rw [he] at h
  by_cases hs:ppavLatticeS L (d5ProbeDir n)%2=0
  · simp only [hs,ite_true] at h ⊢
    apply Prod.ext <;> apply Subtype.ext <;> funext v
    · rw [ppavRectNegativeScalarDeck_value]
      simpa only [map_mul,Complex.conj_conj] using congrArg conj (congrArg Prod.fst (h v))
    · change conj ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n)))*
        (ppavRectNegativeScalarDeck n _ L (ppavNegPair F hS hE r n hd).2).val v=_
      rw [ppavRectNegativeScalarDeck_value]
      simpa only [map_mul,Complex.conj_conj] using congrArg conj (congrArg Prod.snd (h v))
  · simp only [hs,ite_false] at h ⊢
    apply Prod.ext <;> apply Subtype.ext <;> funext v
    · change conj ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n)))*
        (ppavRectNegativeScalarDeck n _ L (ppavNegPair F hS hE r n hd).2).val v=_
      rw [ppavRectNegativeScalarDeck_value]
      simpa only [map_mul,Complex.conj_conj] using congrArg conj (congrArg Prod.fst (h v))
    · rw [ppavRectNegativeScalarDeck_value]
      simpa only [map_mul,Complex.conj_conj] using congrArg conj (congrArg Prod.snd (h v))

private def ppavNegativeRaw (F:PositiveFields) (v:PV):MidMat 10 6 :=
  fun i r=>(ppavNegativeGauge r i v)⁻¹*F r i v

private theorem ppavNegativeRaw_normalized (F:PositiveFields) (r:Fin 6) (i:Fin 10) :
    ppavNegativeNormalized (ppavNegativeRaw F) r i=F r i :=by
  funext v
  change ppavNegativeGauge r i v*((ppavNegativeGauge r i v)⁻¹*F r i v)=_
  rw [←mul_assoc,mul_inv_cancel₀ (ppavNegativeGauge_ne r i v),one_mul]

private theorem ppavNegativeRaw_smooth (F:PositiveFields) (hF:∀ r i,ContDiff ℝ ∞ (F r i)):
    ppavMidSmooth (ppavNegativeRaw F) :=
  fun i r=>((ppavNegativeGauge_smooth r i).inv (ppavNegativeGauge_ne r i)).mul (hF r i)

private theorem ppavNegativeRaw_D (F:PositiveFields) (hF:∀ r i,ContDiff ℝ ∞ (F r i))
    (r:Fin 6) (i:Fin 10) (a:Fin 3) (v:PV):
    ppavNegativeGauge r i v*ppavRectMatrixD a (ppavNegativeRaw F) v i r=
      d5RectD a (F r i) v+
      (2*(Real.pi:ℂ)*(ppavNegativeDegrees i a:ℂ)*(d5RectY v a:ℂ)+ppavNegativeShift r i a)*F r i v :=by
  have h:=ppavNegativeNormalized_D (ppavNegativeRaw F) r i a v
    ((ppavNegativeRaw_smooth F hF i r).differentiable (by simp) v)
  rw [ppavNegativeRaw_normalized] at h
  exact h.symm

private theorem ppavNegativeRaw_deck (F:PositiveFields)
    (hF:ppavPositiveBlocks (fun r i v=>conj (F r i v))):ppavNegDeck (ppavNegativeRaw F) :=by
  intro v L
  apply ppavMetricDual_deck_converse
  apply ppavMetricDualRow_deck_converse
  intro r
  let p:=d5NodePointB r
  let f:=ppavMetricDualRow (ppavNegativeRaw F) r p
  have he(i:Fin 10) (w:PV):d5RectRepresentative p f w i=conj (F r i w):=by
    rw [←ppavNegativeRaw_normalized F r i,ppavNegativeNormalized_eq_dual,Complex.conj_conj]
  apply (d5CentralDualRow_blocks_iff p f).mpr
  constructor
  · intro n hd K w
    rw [he,he]
    exact hF.1 r n hd K w
  · intro n hd K
    simp_rw [he]
    exact hF.2 r n hd K

end
end TruthMines.Results.WeakSemiregularityObstruction
