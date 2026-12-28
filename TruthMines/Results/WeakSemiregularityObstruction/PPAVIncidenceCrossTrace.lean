module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# The genuine dual trace pairing of two distinct incident theta blocks

The normalized trace factors depend on distinct active coordinates.
The existing rectangular Fourier projection proves that their scalar
mean factors exactly; the true matrix trace of opposite off-diagonal
compositions is this scalar product, and hence its mean is one.
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "M₀" => ppavFixedRectSections (0 : Fin 3 → ℤ)

private theorem ppavIncidenceRawBlock_A_diag_active (r n:Fin 6) (a:ℂ) (i:Fin 10)
    (hi:d5BlockLabel i=n) (v w:PV) (h:v (d5ProbeDir n)=w (d5ProbeDir n)):
    (ppavIncidenceRawBlock r n a v*ppavG0 v) i i=
      (ppavIncidenceRawBlock r n a w*ppavG0 w) i i := by
  rw [ppavIncidenceRawBlock_A_diag,ppavIncidenceRawBlock_A_diag,
    ppavIncidenceRawBlock_entry,ppavIncidenceRawBlock_entry,
    ite_eq_left ⟨hi,rfl⟩,ite_eq_left ⟨hi,rfl⟩]
  have hh:v (d5ProbeDir (d5BlockLabel i))=w (d5ProbeDir (d5BlockLabel i)):=by simpa [hi] using h
  rw [ppavIncidenceRawAdjoint_active r i v w hh,ppavIncidenceG_active r i v w hh]

private theorem ppavIncidenceRaw4Trace_active (r n:Fin 6) (v w:PV)
    (h:v (d5ProbeDir n)=w (d5ProbeDir n)):
    (ppavIncidenceRaw4Trace r n).val v=(ppavIncidenceRaw4Trace r n).val w := by
  rw [ppavIncidenceRaw4Trace_A_value,ppavIncidenceRaw4Trace_A_value]
  exact ppavIncidenceRawBlock_A_diag_active r n _ _ (d5RowStart_label n) v w h

private theorem ppavIncidenceRaw2Trace_active (r n:Fin 6) (hd:d5RectDegree n=2) (v w:PV)
    (h:v (d5ProbeDir n)=w (d5ProbeDir n)):
    (ppavIncidenceRaw2Trace r n hd).val v=(ppavIncidenceRaw2Trace r n hd).val w := by
  rw [ppavIncidenceRaw2Trace_A_value,ppavIncidenceRaw2Trace_A_value]
  exact congrArg₂ (·+·)
    (ppavIncidenceRawBlock_A_diag_active r n _ _ (d5RowPairIndex_label n hd 0) v w h)
    (ppavIncidenceRawBlock_A_diag_active r n _ _ (d5RowPairIndex_label n hd 1) v w h)

private theorem ppavIncidenceDegree_two (n:Fin 6) (h:d5RectDegree n≠4):d5RectDegree n=2 := by
  rcases d5ActualCurve_degree_cases n with h4|h2
  · exact False.elim (h h4)
  · exact h2

private def ppavIncidenceRawOf (r n:Fin 6):PV→Matrix (Fin 10) (Fin 6) ℂ :=
  if hd:d5RectDegree n=4 then ppavIncidenceRaw4 r n else
    ppavIncidenceRaw2 r n (ppavIncidenceDegree_two n hd)

private def ppavIncidenceTraceOf (r n:Fin 6):M₀ :=
  if hd:d5RectDegree n=4 then ppavIncidenceRaw4Trace r n else
    ppavIncidenceRaw2Trace r n (ppavIncidenceDegree_two n hd)

private theorem ppavIncidenceTraceOf_mean (r n:Fin 6) (hn:n=r∨n=d5NodeNext r):
    ppavTraceMean 0 1 2 (ppavIncidenceTraceOf r n)=1 := by
  unfold ppavIncidenceTraceOf
  split
  · rename_i hd
    exact ppavIncidenceRaw4Trace_mean r n hd hn
  · rename_i hd
    exact ppavIncidenceRaw2Trace_mean r n (ppavIncidenceDegree_two n hd) hn

private theorem ppavIncidenceTraceOf_active (r n:Fin 6) (v w:PV)
    (h:v (d5ProbeDir n)=w (d5ProbeDir n)):
    (ppavIncidenceTraceOf r n).val v=(ppavIncidenceTraceOf r n).val w := by
  unfold ppavIncidenceTraceOf
  split
  · exact ppavIncidenceRaw4Trace_active r n v w h
  · exact ppavIncidenceRaw2Trace_active r n _ v w h

private theorem ppavIncidenceTraceOf_value (r n:Fin 6) (v:PV):
    (ppavIncidenceTraceOf r n).val v=(ppavG0 v*ppavIncidenceRawOf r n v) r r := by
  unfold ppavIncidenceTraceOf ppavIncidenceRawOf
  split
  · rename_i hd
    exact ppavIncidenceRaw4Trace_value r n hd v
  · rename_i hd
    exact ppavIncidenceRaw2Trace_value r n (ppavIncidenceDegree_two n hd) v

private theorem ppavIncidenceRawOf_offcol (r n s:Fin 6) (hs:s≠r) (v:PV) (i:Fin 10):
    ppavIncidenceRawOf r n v i s=0 := by
  unfold ppavIncidenceRawOf
  split
  · unfold ppavIncidenceRaw4
    rw [ppavIncidenceRawBlock_entry,ite_eq_right (fun h=>hs h.2)]
  · unfold ppavIncidenceRaw2
    rw [ppavIncidenceRawBlock_entry,ite_eq_right (fun h=>hs h.2)]

private theorem ppavIncidenceG_RawOf_offcol (r n s:Fin 6) (hs:s≠r) (v:PV) (t:Fin 6):
    (ppavG0 v*ppavIncidenceRawOf r n v) t s=0 := by
  rw [Matrix.mul_apply]
  simp [ppavIncidenceRawOf_offcol r n s hs v]

private def ppavIncidenceScalarMul (f g:M₀):M₀ :=
  ppavTraceProduct (0:Fin 3→ℤ) f g

private theorem ppavIncidenceAxisMean_constant (i:Fin 3) (f:M₀)
    (hf:∀ v w:PV,v i=w i→f.val v=f.val w):
    ppavFixedRectP 0 i rfl f=ppavTraceConst ((ppavFixedRectP 0 i rfl f).val 0) := by
  apply Subtype.ext
  funext v
  change d5FlatScalarMean (fun q=>f.val (d5AxisInsert i v q))=
    d5FlatScalarMean (fun q=>f.val (d5AxisInsert i 0 q))
  congr 1
  funext q
  apply hf
  simp [d5AxisInsert_apply]

private theorem ppavIncidenceGlobalMean_project (i:Fin 3) (f:M₀):
    ppavTraceMean 0 1 2 f=ppavTraceMean 0 1 2 (ppavFixedRectP 0 i rfl f) := by
  have h:ppavFixedRectD 0 0 i (ppavFixedRectS 0 i rfl 0 ppavZeroShiftSmall f)=
      f-ppavFixedRectP 0 i rfl f:=(ppavFixedRect_flat_inverse 0 0 i rfl ppavZeroShiftSmall f).1
  have he:=congrArg (ppavTraceMean 0 1 2) h
  rw [ppavTraceMean_D 0 1 2 (by decide) (by decide) (by decide),map_sub] at he
  exact sub_eq_zero.mp he.symm

private theorem ppavIncidenceGlobalMean_active (i:Fin 3) (f:M₀)
    (hf:∀ v w:PV,v i=w i→f.val v=f.val w):
    ppavTraceMean 0 1 2 f=(ppavFixedRectP 0 i rfl f).val 0 := by
  rw [ppavIncidenceGlobalMean_project i f,ppavIncidenceAxisMean_constant i f hf,
    ppavTraceMean_const]
  rfl

private theorem ppavIncidenceDistinctAxis_project (i j:Fin 3) (hij:i≠j) (f g:M₀)
    (hf:∀ v w:PV,v i=w i→f.val v=f.val w)
    (hg:∀ v w:PV,v j=w j→g.val v=g.val w):
    ppavFixedRectP 0 i rfl (ppavIncidenceScalarMul f g)=
      ((ppavFixedRectP 0 i rfl f).val 0) • g := by
  apply Subtype.ext
  funext v
  change d5FlatScalarMean (fun q=>f.val (d5AxisInsert i v q)*g.val (d5AxisInsert i v q))=
    ((ppavFixedRectP 0 i rfl f).val 0)*g.val v
  have he:(fun q=>f.val (d5AxisInsert i v q)*g.val (d5AxisInsert i v q))=
      fun q=>g.val v*f.val (d5AxisInsert i v q):=by
    funext q
    rw [hg (d5AxisInsert i v q) v (by simp [d5AxisInsert_apply,Ne.symm hij]),mul_comm]
  rw [he,d5FlatScalarMean_mul]
  have h:=congrArg (fun x:M₀=>x.val v) (ppavIncidenceAxisMean_constant i f hf)
  change d5FlatScalarMean (fun q=>f.val (d5AxisInsert i v q))=(ppavFixedRectP 0 i rfl f).val 0 at h
  rw [h,mul_comm]

/-- The precise scalar pairing of distinct active-axis factors, using
only the genuine rectangular projection and true derivative homotopy. -/
private theorem ppavIncidenceDistinctAxis_mean_mul (i j:Fin 3) (hij:i≠j) (f g:M₀)
    (hf:∀ v w:PV,v i=w i→f.val v=f.val w)
    (hg:∀ v w:PV,v j=w j→g.val v=g.val w):
    ppavTraceMean 0 1 2 (ppavIncidenceScalarMul f g)=
      ppavTraceMean 0 1 2 f*ppavTraceMean 0 1 2 g := by
  rw [ppavIncidenceGlobalMean_project i (ppavIncidenceScalarMul f g),
    ppavIncidenceDistinctAxis_project i j hij f g hf hg,map_smul,
    ←ppavIncidenceGlobalMean_active i f hf]
  rfl

private def ppavIncidenceCrossTrace (r n m:Fin 6):M₀ :=
  ppavIncidenceScalarMul (ppavIncidenceTraceOf r n) (ppavIncidenceTraceOf r m)

/-- The normalized pairing is one for the two true incident blocks on
distinct active axes. -/
private theorem ppavIncidenceCrossTrace_mean (r n m:Fin 6)
    (hn:n=r∨n=d5NodeNext r) (hm:m=r∨m=d5NodeNext r)
    (haxis:d5ProbeDir n≠d5ProbeDir m):
    ppavTraceMean 0 1 2 (ppavIncidenceCrossTrace r n m)=1 := by
  unfold ppavIncidenceCrossTrace
  rw [ppavIncidenceDistinctAxis_mean_mul _ _ haxis _ _
    (ppavIncidenceTraceOf_active r n) (ppavIncidenceTraceOf_active r m),
    ppavIncidenceTraceOf_mean r n hn,ppavIncidenceTraceOf_mean r m hm,one_mul]

private theorem ppavIncidenceCrossTrace_value (r n m:Fin 6) (v:PV):
    (ppavIncidenceCrossTrace r n m).val v =
      Matrix.trace ((ppavIncidenceRawOf r n v*ppavG0 v)*(ppavIncidenceRawOf r m v*ppavG0 v)) := by
  let G:=ppavG0 v
  let S:=ppavIncidenceRawOf r n v
  let T:=ppavIncidenceRawOf r m v
  change (ppavIncidenceTraceOf r n).val v*(ppavIncidenceTraceOf r m).val v=
    Matrix.trace ((S*G)*(T*G))
  rw [ppavIncidenceTraceOf_value,ppavIncidenceTraceOf_value]
  change (G*S) r r*(G*T) r r = _
  have h:Matrix.trace ((S*G)*(T*G))=Matrix.trace ((G*T)*(G*S)):=by
    calc
      _ = Matrix.trace (S*(G*(T*G))) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((G*(T*G))*S) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h]
  unfold Matrix.trace
  rw [Finset.sum_eq_single r]
  · change (G*S) r r*(G*T) r r=∑ k:Fin 6,(G*T) r k*(G*S) k r
    rw [Finset.sum_eq_single r]
    · exact mul_comm _ _
    · intro k _ hk
      rw [show (G*T) r k=0 from ppavIncidenceG_RawOf_offcol r m k hk v r,zero_mul]
    · simp
  · intro s _ hs
    change (∑ k:Fin 6,(G*T) s k*(G*S) k s)=0
    apply Finset.sum_eq_zero
    intro k _
    rw [show (G*S) k s=0 from ppavIncidenceG_RawOf_offcol r n s hs v k,mul_zero]
  · simp

private theorem ppavIncidenceRawBlock_project (r n:Fin 6) (a:ℂ) (v:PV):
    ppavIncidenceAProjector n*ppavIncidenceRawBlock r n a v=ppavIncidenceRawBlock r n a v := by
  ext i j
  rw [ppavIncidenceAProjector,Matrix.diagonal_mul,ppavIncidenceRawBlock_entry]
  by_cases h:d5BlockLabel i=n <;> simp [h]

private theorem ppavIncidenceRawOf_project (r n:Fin 6) (v:PV):
    ppavIncidenceAProjector n*ppavIncidenceRawOf r n v=ppavIncidenceRawOf r n v := by
  unfold ppavIncidenceRawOf
  split
  · exact ppavIncidenceRawBlock_project r n _ v
  · exact ppavIncidenceRawBlock_project r n _ v

/-- The same pairing for the literal off-diagonal Hom blocks, with the
opposite source component projectors explicitly inserted. -/
private theorem ppavIncidenceCrossTrace_projected_value (r n m:Fin 6) (v:PV):
    (ppavIncidenceCrossTrace r n m).val v =
      Matrix.trace ((ppavIncidenceRawOf r n v*(ppavG0 v*ppavIncidenceAProjector m))*
        (ppavIncidenceRawOf r m v*(ppavG0 v*ppavIncidenceAProjector n))) := by
  let G:=ppavG0 v
  let S:=ppavIncidenceRawOf r n v
  let T:=ppavIncidenceRawOf r m v
  let Pn:=ppavIncidenceAProjector n
  let Pm:=ppavIncidenceAProjector m
  have hn:Pn*S=S:=ppavIncidenceRawOf_project r n v
  have hm:Pm*T=T:=ppavIncidenceRawOf_project r m v
  rw [ppavIncidenceCrossTrace_value]
  change Matrix.trace ((S*G)*(T*G))=Matrix.trace ((S*(G*Pm))*(T*(G*Pn)))
  symm
  calc
    _ = Matrix.trace ((S*G)*(Pm*T)*G*Pn) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (((S*G)*(T*G))*Pn) := by rw [hm];simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Pn*((S*G)*(T*G))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Pn*S)*G*(T*G)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hn]

end
end TruthMines.Results.WeakSemiregularityObstruction
