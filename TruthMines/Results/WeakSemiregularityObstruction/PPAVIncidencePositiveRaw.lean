module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidencePositiveActive
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Raw reconstruction of a positive active-axis primitive

The original positive rectangular normalization is inverted using the
same node and theta gauges. The exact original row automorphy is restored
by the established scalar/pair block characterization.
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

private abbrev PositiveMat := Matrix (Fin 6) (Fin 10) ℂ
private abbrev PositiveFields := Fin 6→Fin 10→PV→ℂ

private def ppavPositiveRaw (F:PositiveFields) (v:PV):PositiveMat :=
  fun r i=>ppavNegativeGauge r i v*F r i v

private def ppavPositiveRawRow (F:PositiveFields) (r:Fin 6) (v:PV):Fin 10→ℂ :=
  (d5FlatNodeGauge r (d5NodePointB r) v)⁻¹ • ppavPositiveRaw F v r

private theorem ppavPositiveRawRow_rep (F:PositiveFields) (r:Fin 6) (v:PV) (i:Fin 10):
    d5RectRepresentative (d5NodePointB r) (ppavPositiveRawRow F r) v i=F r i v := by
  unfold d5RectRepresentative ppavPositiveRawRow ppavPositiveRaw ppavNegativeGauge
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp [d5RectGauge_ne,d5FlatNodeGauge_nonzero]

private def ppavPositiveBlocks (F:PositiveFields):Prop :=
  (∀ r n:Fin 6,d5RectDegree n=4→∀ (L:LL) v,
    d5RectDeckScalar n L v*F r (d5RowStart n) (v+ppavZCoord L.val)=F r (d5RowStart n) v) ∧
  (∀ r n:Fin 6,d5RectDegree n=2→∀ L:LL,
    d5RectPairDeckFun n L (F r (d5RowPairIndex n 0)) (F r (d5RowPairIndex n 1))=
      (F r (d5RowPairIndex n 0),F r (d5RowPairIndex n 1)))

private theorem ppavPositiveRaw_deck (F:PositiveFields) (hF:ppavPositiveBlocks F)
    (v:PV) (L:LL):
    ppavPositiveRaw F (v+ppavZCoord L.val)*ppavJE10 L v=ppavJ6 L*ppavPositiveRaw F v := by
  have hRow (r:Fin 6):d5CentralDualRow (d5NodePointB r) (ppavPositiveRawRow F r):=by
    apply (d5CentralDualRow_blocks_iff _ _).mpr
    constructor
    · intro n hn K z
      rw [ppavPositiveRawRow_rep,ppavPositiveRawRow_rep]
      exact hF.1 r n hn K z
    · intro n hn K
      simp_rw [ppavPositiveRawRow_rep]
      exact hF.2 r n hn K
  ext r i
  let p:=d5NodePointB r
  let v':=v+ppavZCoord L.val
  let lam:=d5FlatNodeGauge r p
  let χ:=Complex.exp (-2*(Real.pi:ℂ)*Complex.I*∑ i:Fin 3,p i*(ppavLatticeS L i:ℂ))
  let k:=Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L)
  have h:=hRow r L v
  change ((lam v')⁻¹ • ppavPositiveRaw F v' r) ᵥ* ppavJE10 L v=
    χ • ((lam v)⁻¹ • ppavPositiveRaw F v r) at h
  rw [Matrix.smul_vecMul,smul_smul] at h
  have hh:=congrArg (fun f:Fin 10→ℂ=>lam v'*f i) h
  simp only [Pi.smul_apply,smul_eq_mul] at hh
  rw [←mul_assoc,mul_inv_cancel₀ (d5FlatNodeGauge_nonzero r p v'),one_mul] at hh
  rw [ppavJ6,Matrix.diagonal_mul]
  change (ppavPositiveRaw F v' r ᵥ* ppavJE10 L v) i=k*ppavPositiveRaw F v r i
  rw [hh]
  have hfac:=d5FlatNodeGauge_factor r p v L
  have hexp : Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(∑ i:Fin 3,p i*(ppavLatticeS L i:ℂ))+
      2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L)=χ*k⁻¹ := by
    unfold χ k
    rw [←Complex.exp_neg,←Complex.exp_add]
    congr 1;ring
  rw [hexp] at hfac
  have hscalar:lam v'*(χ*(lam v)⁻¹)=k := by
    change lam v'*(χ*k⁻¹)=lam v at hfac
    have hk:k≠0:=Complex.exp_ne_zero _
    have hfac':lam v'*χ=k*lam v:=by field_simp [hk] at hfac;exact hfac
    rw [←mul_assoc,hfac',mul_assoc,mul_inv_cancel₀ (d5FlatNodeGauge_nonzero r p v),mul_one]
  rw [←mul_assoc,hscalar]

private theorem ppavPositiveRaw_smooth (F:PositiveFields) (hF:∀ r i,ContDiff ℝ ∞ (F r i))
    (r:Fin 6) (i:Fin 10):ContDiff ℝ ∞ (fun v=>ppavPositiveRaw F v r i) :=
  (ppavNegativeGauge_smooth r i).mul (hF r i)

private theorem ppavPositiveRaw_D (F:PositiveFields) (hF:∀ r i,ContDiff ℝ ∞ (F r i))
    (r:Fin 6) (i:Fin 10) (a:Fin 3) (v:PV):
    ppavRectMatrixD a (ppavPositiveRaw F) v r i=
      ppavNegativeGauge r i v*(d5RectD a (F r i) v+
        (2*(Real.pi:ℂ)*(d5RectBlockDegree (d5BlockLabel i) a:ℂ)*(d5RectY v a:ℂ)+
          d5BlockWeight (d5BlockLabel i) a (d5NodePointB r))*F r i v) := by
  change d5RectD a (fun v=>ppavNegativeGauge r i v*F r i v) v=_
  rw [d5RectD_mul a ((ppavNegativeGauge_smooth r i).differentiable (by simp) v)
    ((hF r i).differentiable (by simp) v),ppavNegativeGauge_D,ppavNegativeDegrees_eq,ppavNegativeShift_eq]
  simp only [Pi.neg_apply,Int.cast_neg]
  ring

private theorem ppavIncidencePositive4_fixed_value (n:Fin 6) (p:PV) (hd:d5RectDegree n=4)
    (f:M (d5RectBlockDegree n)) (hf:(ppavIncidencePositive4 n p hd).mean f=f) (L:LL) (v:PV):
    d5RectDeckScalar n L v*f.val (v+ppavZCoord L.val)=f.val v := by
  have h:=((ppavIncidencePositive4 n p hd).fixed_iff f).mp hf L
  rw [ppavIncidencePositive4_T] at h
  have he:=congrArg (fun x:M (d5RectBlockDegree n)=>x.val v) h
  rwa [ppavRectScalarDeck_value] at he

private theorem ppavIncidencePositive2_fixed_value (n:Fin 6) (p:PV) (hd:d5RectDegree n=2)
    (f:M (d5RectBlockDegree n)×M (d5RectBlockDegree n))
    (hf:(ppavIncidencePositive2 n p hd).mean f=f) (L:LL):
    d5RectPairDeckFun n L f.1.val f.2.val=(f.1.val,f.2.val) := by
  have h:=((ppavIncidencePositive2 n p hd).fixed_iff f).mp hf L
  rw [ppavIncidencePositive2_T] at h
  unfold d5RectPairDeckFun
  by_cases hs:ppavLatticeS L (d5ProbeDir n)%2=0
  · simp only [hs,ite_true] at h ⊢
    apply Prod.ext <;> funext v
    · have he:=congrArg (fun x:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)=>x.1.val v) h
      exact (ppavRectScalarDeck_value n p L f.1 v).symm.trans he
    · have he:=congrArg (fun x:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)=>x.2.val v) h
      change (-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))*(ppavRectScalarDeck n p L f.2).val v=f.2.val v at he
      rwa [ppavRectScalarDeck_value] at he
  · simp only [hs,ite_false] at h ⊢
    apply Prod.ext <;> funext v
    · have he:=congrArg (fun x:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)=>x.1.val v) h
      change (-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))*(ppavRectScalarDeck n p L f.2).val v=f.1.val v at he
      rwa [ppavRectScalarDeck_value] at he
    · have he:=congrArg (fun x:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)=>x.2.val v) h
      exact (ppavRectScalarDeck_value n p L f.1 v).symm.trans he

private def ppavPositiveFields4 (r n:Fin 6) (f:M (d5RectBlockDegree n)):PositiveFields :=
  fun s i v=>if s=r∧d5BlockLabel i=n then f.val v else 0

private def ppavPositiveFields2 (r n:Fin 6) (f:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)):PositiveFields :=
  fun s i v=>if s=r∧d5BlockLabel i=n then
    if i=d5RowPairIndex n 0 then f.1.val v else f.2.val v else 0

private theorem ppavPositiveFields4_blocks (r n:Fin 6) (hd:d5RectDegree n=4)
    (f:M (d5RectBlockDegree n))
    (hf:(ppavIncidencePositive4 n (d5NodePointB r) hd).mean f=f):
    ppavPositiveBlocks (ppavPositiveFields4 r n f) := by
  constructor
  · intro s t ht L v
    by_cases h:s=r∧t=n
    · rcases h with ⟨hs,htn⟩
      subst s
      subst t
      simpa [ppavPositiveFields4,d5RowStart_label] using
        ppavIncidencePositive4_fixed_value n (d5NodePointB r) hd f hf L v
    · simp [ppavPositiveFields4,d5RowStart_label,h]
  · intro s t ht L
    have h:t≠n:=by intro h;subst t;rw [hd] at ht;norm_num at ht
    have h0:(ppavPositiveFields4 r n f s (d5RowPairIndex t 0))=(fun _=>0):=by
      funext v;simp [ppavPositiveFields4,d5RowPairIndex_label t ht 0,h]
    have h1:(ppavPositiveFields4 r n f s (d5RowPairIndex t 1))=(fun _=>0):=by
      funext v;simp [ppavPositiveFields4,d5RowPairIndex_label t ht 1,h]
    rw [h0,h1]
    unfold d5RectPairDeckFun
    split <;> simp

private theorem ppavPositiveFields2_blocks (r n:Fin 6) (hd:d5RectDegree n=2)
    (f:M (d5RectBlockDegree n)×M (d5RectBlockDegree n))
    (hf:(ppavIncidencePositive2 n (d5NodePointB r) hd).mean f=f):
    ppavPositiveBlocks (ppavPositiveFields2 r n f) := by
  constructor
  · intro s t ht L v
    have h:t≠n:=by intro h;subst t;rw [hd] at ht;norm_num at ht
    simp [ppavPositiveFields2,d5RowStart_label,h]
  · intro s t ht L
    by_cases h:s=r∧t=n
    · rcases h with ⟨hs,htn⟩
      subst s
      subst t
      have hi:d5RowPairIndex n 1≠d5RowPairIndex n 0:=by fin_cases n <;> decide
      have h0:(ppavPositiveFields2 r n f r (d5RowPairIndex n 0))=f.1.val:=by
        funext v;simp [ppavPositiveFields2,d5RowPairIndex_label n hd 0]
      have h1:(ppavPositiveFields2 r n f r (d5RowPairIndex n 1))=f.2.val:=by
        funext v;simp [ppavPositiveFields2,d5RowPairIndex_label n hd 1,hi]
      rw [h0,h1]
      exact ppavIncidencePositive2_fixed_value n (d5NodePointB r) hd f hf L
    · have h0:(ppavPositiveFields2 r n f s (d5RowPairIndex t 0))=(fun _=>0):=by
        funext v;simp [ppavPositiveFields2,d5RowPairIndex_label t ht 0,h]
      have h1:(ppavPositiveFields2 r n f s (d5RowPairIndex t 1))=(fun _=>0):=by
        funext v;simp [ppavPositiveFields2,d5RowPairIndex_label t ht 1,h]
      rw [h0,h1]
      unfold d5RectPairDeckFun
      split <;> simp

end
end TruthMines.Results.WeakSemiregularityObstruction
