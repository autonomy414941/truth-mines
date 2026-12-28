module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Raw matrix realization of the normalized incidence representatives

The Hermitian adjoint on the actual inverse metric is cut by the original
six theta-block and six node projectors. Its full lattice automorphy is
derived from the genuine G0 intertwiner and the original metric law.
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice

private theorem ppavIncidenceJE10_offlabel (L:LL) (v:PV) (i j:Fin 10)
    (h:d5BlockLabel i≠d5BlockLabel j):ppavJE10 L v i j=0 := by
  change d5RawLabel (ppavBlock10Equiv.symm i)≠d5RawLabel (ppavBlock10Equiv.symm j) at h
  change ppavJE10Raw L v (ppavBlock10Equiv.symm i) (ppavBlock10Equiv.symm j)=0
  generalize ha:ppavBlock10Equiv.symm i=a at h ⊢
  generalize hb:ppavBlock10Equiv.symm j=b at h ⊢
  rcases a with (((a|a)|(a|a))|(a|a)) <;>
    rcases b with (((b|b)|(b|b))|(b|b)) <;>
    simp only [d5RawLabel,Sum.elim_inl,Sum.elim_inr] at h <;>
    first | contradiction | rfl

private def ppavIncidenceAProjector (n:Fin 6):Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.diagonal (fun i=>if d5BlockLabel i=n then 1 else 0)

private def ppavIncidenceBProjector (r:Fin 6):Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal (fun s=>if s=r then 1 else 0)

private theorem ppavIncidenceAProjector_comm (n:Fin 6) (L:LL) (v:PV) :
    ppavIncidenceAProjector n*ppavJE10 L v=ppavJE10 L v*ppavIncidenceAProjector n := by
  ext i j
  rw [ppavIncidenceAProjector,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h:d5BlockLabel i=d5BlockLabel j
  · rw [h,mul_comm]
  · rw [ppavIncidenceJE10_offlabel L v i j h,mul_zero,zero_mul]

private theorem ppavIncidenceBProjector_comm (r:Fin 6) (L:LL) :
    ppavIncidenceBProjector r*ppavJ6 L=ppavJ6 L*ppavIncidenceBProjector r := by
  rw [ppavIncidenceBProjector,ppavJ6,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

private def ppavIncidenceFullRaw (v:PV):Matrix (Fin 10) (Fin 6) ℂ :=
  ppavD10 v*(ppavG0 v)ᴴ

private theorem ppavIncidenceFullRaw_deck (L:LL) (v:PV) :
    ppavIncidenceFullRaw (v+ppavZCoord L.val)*ppavJ6 L=
      ppavJE10 L v*ppavIncidenceFullRaw v := by
  let J:=ppavJE10 L v
  let K:=ppavJ6 L
  let w:=v+ppavZCoord L.val
  have h:=congrArg Matrix.conjTranspose (ppavG0_intertwine_JE10 L v)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at h
  change Jᴴ*(ppavG0 w)ᴴ=(ppavG0 v)ᴴ*Kᴴ at h
  have hm:ppavD10 w=J*ppavD10 v*Jᴴ:=(ppavJE10_mul_D10 L v).symm
  change (ppavD10 w*(ppavG0 w)ᴴ)*K=J*(ppavD10 v*(ppavG0 v)ᴴ)
  rw [hm]
  calc
    _ = J*ppavD10 v*(Jᴴ*(ppavG0 w)ᴴ)*K := by simp only [Matrix.mul_assoc]
    _ = J*ppavD10 v*((ppavG0 v)ᴴ*Kᴴ)*K := by rw [h]
    _ = _ := by simp only [Matrix.mul_assoc,show Kᴴ*K=1 from ppavJ6_conjTranspose_mul L,Matrix.mul_one]

/-- A single genuine node/component incidence, supported in its original
matrix block. The scalar coefficient allows either normalized moment
without changing any of the lattice or derivative equations. -/
private def ppavIncidenceRawBlock (r n:Fin 6) (a:ℂ) (v:PV):Matrix (Fin 10) (Fin 6) ℂ :=
  a • (ppavIncidenceAProjector n*ppavIncidenceFullRaw v*ppavIncidenceBProjector r)

private theorem ppavIncidenceRawBlock_deck (r n:Fin 6) (a:ℂ) (L:LL) (v:PV) :
    ppavIncidenceRawBlock r n a (v+ppavZCoord L.val)*ppavJ6 L=
      ppavJE10 L v*ppavIncidenceRawBlock r n a v := by
  unfold ppavIncidenceRawBlock
  rw [Matrix.smul_mul,Matrix.mul_smul]
  congr 1
  calc
    _=ppavIncidenceAProjector n*ppavIncidenceFullRaw (v+ppavZCoord L.val)*
        (ppavIncidenceBProjector r*ppavJ6 L):=by rw [Matrix.mul_assoc]
    _=ppavIncidenceAProjector n*(ppavIncidenceFullRaw (v+ppavZCoord L.val)*ppavJ6 L)*
        ppavIncidenceBProjector r:=by rw [ppavIncidenceBProjector_comm];simp only [Matrix.mul_assoc]
    _=ppavIncidenceAProjector n*(ppavJE10 L v*ppavIncidenceFullRaw v)*ppavIncidenceBProjector r:=by
      rw [ppavIncidenceFullRaw_deck]
    _=ppavJE10 L v*(ppavIncidenceAProjector n*ppavIncidenceFullRaw v*ppavIncidenceBProjector r):=by
      rw [←Matrix.mul_assoc (ppavIncidenceAProjector n),ppavIncidenceAProjector_comm]
      simp only [Matrix.mul_assoc]

private theorem ppavIncidenceRawBlock_entry (r n:Fin 6) (a:ℂ) (v:PV)
    (i:Fin 10) (s:Fin 6) :
    ppavIncidenceRawBlock r n a v i s=
      if d5BlockLabel i=n ∧ s=r then a*ppavIncidenceRawAdjoint r i v else 0 := by
  unfold ppavIncidenceRawBlock ppavIncidenceFullRaw ppavIncidenceAProjector ppavIncidenceBProjector
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,Matrix.diagonal_mul,
    ppavD10_eq_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply,ppavIncidenceRawAdjoint_formula]
  by_cases hi:d5BlockLabel i=n <;> by_cases hs:s=r <;> simp [hi,hs,mul_assoc]

private theorem ppavIncidenceRawBlock_smooth (r n:Fin 6) (a:ℂ) (i:Fin 10) (s:Fin 6) :
    ContDiff ℝ ∞ (fun v=>ppavIncidenceRawBlock r n a v i s) := by
  by_cases h:d5BlockLabel i=n ∧ s=r
  · have he:(fun v=>ppavIncidenceRawBlock r n a v i s)=
      fun v=>a*ppavIncidenceRawAdjoint r i v:=by funext v;rw [ppavIncidenceRawBlock_entry,ite_eq_left h]
    rw [he]
    exact contDiff_const.mul (ppavIncidenceRawAdjoint_smooth r i)
  · have he:(fun v=>ppavIncidenceRawBlock r n a v i s)=(fun _=>0):=by
      funext v;rw [ppavIncidenceRawBlock_entry,ite_eq_right h]
    rw [he]
    exact contDiff_const

private theorem ppavIncidenceRawBlock_inactive (r n:Fin 6) (a:ℂ) (j:Fin 3)
    (hj:j≠d5ProbeDir n) (v:PV) :
    ppavRectMatrixD j (ppavIncidenceRawBlock r n a) v=0 := by
  ext i s
  change d5RectD j (fun v=>ppavIncidenceRawBlock r n a v i s) v=0
  by_cases h:d5BlockLabel i=n ∧ s=r
  · have he:(fun v=>ppavIncidenceRawBlock r n a v i s)=
      fun v=>a*ppavIncidenceRawAdjoint r i v:=by funext v;rw [ppavIncidenceRawBlock_entry,ite_eq_left h]
    rw [he,d5RectD_mul j (differentiableAt_const a)
      ((ppavIncidenceRawAdjoint_smooth r i).differentiable (by simp) v),
      ppavIncidenceRawAdjoint_inactive r i j (by simpa only [h.1] using hj)]
    simp [d5RectD]
  · have he:(fun v=>ppavIncidenceRawBlock r n a v i s)=(fun _=>0):=by
      funext v;rw [ppavIncidenceRawBlock_entry,ite_eq_right h]
    rw [he]
    simp [d5RectD]

private theorem ppavIncidenceRawBlock_normalized (r n:Fin 6) (a:ℂ)
    (i:Fin 10) (hi:d5BlockLabel i=n) (v:PV) :
    ppavNegativeNormalized (ppavIncidenceRawBlock r n a) r i v=
      a*conj (ppavGNormalized r i v) := by
  rw [ppavNegativeNormalized,ppavIncidenceRawBlock_entry,ite_eq_left ⟨hi,rfl⟩,
    ppavIncidenceRawAdjoint]
  calc
    _=a*(ppavNegativeGauge r i v*(ppavNegativeGauge r i v)⁻¹)*conj (ppavGNormalized r i v):=by ring
    _=_:=by rw [mul_inv_cancel₀ (ppavNegativeGauge_ne r i v),mul_one]

private def ppavIncidenceRaw4 (r n:Fin 6):PV→Matrix (Fin 10) (Fin 6) ℂ :=
  ppavIncidenceRawBlock r n (ppavIncidenceNormConst4 r n)⁻¹

private def ppavIncidenceRaw2 (r n:Fin 6) (hd:d5RectDegree n=2):PV→Matrix (Fin 10) (Fin 6) ℂ :=
  ppavIncidenceRawBlock r n (ppavIncidenceNormConst2 r n hd)⁻¹

/-- Raw representatives have precisely the normalized moment of the genuine
rank-one or rank-two rectangle, with the actual deck-invariant normalization. -/
private theorem ppavIncidenceRaw4_normalized (r n:Fin 6) (v:PV) :
    ppavNegativeNormalized (ppavIncidenceRaw4 r n) r (d5RowStart n) v =
      (ppavIncidenceNegative4Representative r n).val v := by
  rw [ppavIncidenceRaw4,ppavIncidenceRawBlock_normalized r n _ _ (d5RowStart_label n)]
  rfl

private theorem ppavIncidenceRaw2_normalized (r n:Fin 6) (hd:d5RectDegree n=2) (v:PV) :
    (ppavNegativeNormalized (ppavIncidenceRaw2 r n hd) r (d5RowPairIndex n 0) v,
      ppavNegativeNormalized (ppavIncidenceRaw2 r n hd) r (d5RowPairIndex n 1) v) =
    ((ppavIncidenceNegative2Representative r n hd).1.val v,
      (ppavIncidenceNegative2Representative r n hd).2.val v) := by
  rw [ppavIncidenceRaw2,ppavIncidenceRawBlock_normalized r n _ _ (d5RowPairIndex_label n hd 0),
    ppavIncidenceRawBlock_normalized r n _ _ (d5RowPairIndex_label n hd 1)]
  rfl

/-- The scalar rectangular trace mean is independent of the order of the
three actual axes, by the already verified Fourier homotopy. -/
private theorem ppavIncidenceMean_order (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (f:ppavFixedRectSections (0:Fin 3→ℤ)) :
    ppavTraceMean 0 1 2 f=ppavTraceMean j k l f := by
  let D:=ppavFixedRectD (0:Fin 3→ℤ) (0:Fin 3→ℂ)
  let S i:=ppavFixedRectS (0:Fin 3→ℤ) i rfl 0 ppavZeroShiftSmall
  let P i:=ppavFixedRectP (0:Fin 3→ℤ) i rfl
  have h (i:Fin 3) (x:ppavFixedRectSections (0:Fin 3→ℤ)):D i (S i x)=x-P i x:=
    (ppavFixedRect_flat_inverse (0:Fin 3→ℤ) (0:Fin 3→ℂ) i rfl ppavZeroShiftSmall x).1
  have he:f=D k (S k f)+D l (S l (P k f))+D j (S j (P l (P k f)))+
      P j (P l (P k f)) := by rw [h,h,h];abel
  nth_rw 1 [he]
  simp only [map_add,ppavTraceMean_D 0 1 2 (by decide) (by decide) (by decide),zero_add,D]
  change ppavTraceMean 0 1 2 (ppavFixedRectP 0 j rfl (ppavFixedRectP 0 l rfl
    (ppavFixedRectP 0 k rfl f)))=_
  rw [ppavTraceMean_allMean j k l hjk hjl hkl,ppavTraceMean_const]

private def ppavIncidenceRaw4Trace (r n:Fin 6):ppavFixedRectSections (0:Fin 3→ℤ) :=
  ppavTraceProduct (d5RectBlockDegree n) (ppavIncidenceNegative4Representative r n)
    (ppavGBlock r n (d5RowStart n) (d5RowStart_label n))

private def ppavIncidenceRaw2Trace (r n:Fin 6) (hd:d5RectDegree n=2):
    ppavFixedRectSections (0:Fin 3→ℤ) :=
  ppavTraceProduct (d5RectBlockDegree n) (ppavIncidenceNegative2Representative r n hd).1
    (ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0)) +
  ppavTraceProduct (d5RectBlockDegree n) (ppavIncidenceNegative2Representative r n hd).2
    (ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))

/-- The trace moment one is now measured using the same fixed order as
the genuine flat endomorphism cohomology. -/
private theorem ppavIncidenceRaw4Trace_mean (r n:Fin 6) (hd:d5RectDegree n=4)
    (hn:n=r∨n=d5NodeNext r) :
    ppavTraceMean 0 1 2 (ppavIncidenceRaw4Trace r n)=1 := by
  let j:=d5ProbeDir n
  rw [ppavIncidenceMean_order j (j+1) (j+2)
    ((by decide:∀ a:Fin 3,a≠a+1) j)
    ((by decide:∀ a:Fin 3,a≠a+2) j)
    ((by decide:∀ a:Fin 3,a+1≠a+2) j)]
  exact (ppavIncidenceNegative4Representative_spec r n hd hn).2.2

private theorem ppavIncidenceRaw2Trace_mean (r n:Fin 6) (hd:d5RectDegree n=2)
    (hn:n=r∨n=d5NodeNext r) :
    ppavTraceMean 0 1 2 (ppavIncidenceRaw2Trace r n hd)=1 := by
  let j:=d5ProbeDir n
  rw [ppavIncidenceMean_order j (j+1) (j+2)
    ((by decide:∀ a:Fin 3,a≠a+1) j)
    ((by decide:∀ a:Fin 3,a≠a+2) j)
    ((by decide:∀ a:Fin 3,a+1≠a+2) j)]
  unfold ppavIncidenceRaw2Trace
  rw [map_add]
  exact (ppavIncidenceNegative2Representative_spec r n hd hn).2.2

private theorem ppavIncidenceRawBlock_G_sum (r n:Fin 6) (a:ℂ) (v:PV):
    (ppavG0 v*ppavIncidenceRawBlock r n a v) r r=
      ∑ i∈Finset.univ.filter (fun i:Fin 10=>d5BlockLabel i=n),
        ppavG0 v r i*ppavIncidenceRawBlock r n a v i r := by
  rw [Matrix.mul_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:d5BlockLabel i=n
  · simp [hi]
  · simp [hi,ppavIncidenceRawBlock_entry]

/-- Exact pointwise identification of the normalized trace product with
the original raw matrix composition at the actual node. -/
private theorem ppavIncidenceRaw4Trace_value (r n:Fin 6) (hd:d5RectDegree n=4) (v:PV) :
    (ppavIncidenceRaw4Trace r n).val v=(ppavG0 v*ppavIncidenceRaw4 r n v) r r := by
  unfold ppavIncidenceRaw4Trace
  change (ppavIncidenceNegative4Representative r n).val v*
    ppavGNormalized r (d5RowStart n) v=_
  rw [←ppavIncidenceRaw4_normalized r n v,ppavNegativeNormalized,
    show ppavIncidenceRaw4 r n=ppavIncidenceRawBlock r n (ppavIncidenceNormConst4 r n)⁻¹ from rfl,
    ppavIncidenceRawBlock_G_sum,ppavBlockFilter4 n hd,Finset.sum_singleton,
    ←ppavGNormalized_product]
  ring

private theorem ppavIncidenceRaw2Trace_value (r n:Fin 6) (hd:d5RectDegree n=2) (v:PV) :
    (ppavIncidenceRaw2Trace r n hd).val v=(ppavG0 v*ppavIncidenceRaw2 r n hd v) r r := by
  unfold ppavIncidenceRaw2Trace
  let i₀:=d5RowPairIndex n 0
  let i₁:=d5RowPairIndex n 1
  have hi:i₀≠i₁:=by fin_cases n <;> decide
  change (ppavIncidenceNegative2Representative r n hd).1.val v*ppavGNormalized r i₀ v+
    (ppavIncidenceNegative2Representative r n hd).2.val v*ppavGNormalized r i₁ v=_
  have h₀ : ppavNegativeNormalized (ppavIncidenceRaw2 r n hd) r (d5RowPairIndex n 0) v =
      (ppavIncidenceNegative2Representative r n hd).1.val v :=
    congrArg Prod.fst (ppavIncidenceRaw2_normalized r n hd v)
  have h₁ : ppavNegativeNormalized (ppavIncidenceRaw2 r n hd) r (d5RowPairIndex n 1) v =
      (ppavIncidenceNegative2Representative r n hd).2.val v :=
    congrArg Prod.snd (ppavIncidenceRaw2_normalized r n hd v)
  rw [←h₀,←h₁,ppavNegativeNormalized,ppavNegativeNormalized,
    show ppavIncidenceRaw2 r n hd=ppavIncidenceRawBlock r n (ppavIncidenceNormConst2 r n hd)⁻¹ from rfl,
    ppavIncidenceRawBlock_G_sum,ppavBlockFilter2 n hd,Finset.sum_pair hi,
    ←ppavGNormalized_product,←ppavGNormalized_product]
  ring

private theorem ppavIncidenceRawBlock_A_diag (r n:Fin 6) (a:ℂ) (v:PV) (i:Fin 10):
    (ppavIncidenceRawBlock r n a v*ppavG0 v) i i=
      ppavIncidenceRawBlock r n a v i r*ppavG0 v r i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single r]
  · intro s _ hs
    rw [ppavIncidenceRawBlock_entry,ite_eq_right (fun h=>hs h.2),zero_mul]
  · simp

private theorem ppavIncidenceRaw4Trace_A_value (r n:Fin 6) (v:PV) :
    (ppavIncidenceRaw4Trace r n).val v=
      (ppavIncidenceRaw4 r n v*ppavG0 v) (d5RowStart n) (d5RowStart n) := by
  unfold ppavIncidenceRaw4Trace
  change (ppavIncidenceNegative4Representative r n).val v*ppavGNormalized r (d5RowStart n) v=_
  rw [←ppavIncidenceRaw4_normalized r n v,ppavNegativeNormalized,
    show ppavIncidenceRaw4 r n=ppavIncidenceRawBlock r n (ppavIncidenceNormConst4 r n)⁻¹ from rfl,
    ppavIncidenceRawBlock_A_diag,←ppavGNormalized_product]
  ring

private theorem ppavIncidenceRaw2Trace_A_value (r n:Fin 6) (hd:d5RectDegree n=2) (v:PV) :
    (ppavIncidenceRaw2Trace r n hd).val v=
      (ppavIncidenceRaw2 r n hd v*ppavG0 v) (d5RowPairIndex n 0) (d5RowPairIndex n 0)+
      (ppavIncidenceRaw2 r n hd v*ppavG0 v) (d5RowPairIndex n 1) (d5RowPairIndex n 1) := by
  unfold ppavIncidenceRaw2Trace
  change (ppavIncidenceNegative2Representative r n hd).1.val v*
    ppavGNormalized r (d5RowPairIndex n 0) v+
    (ppavIncidenceNegative2Representative r n hd).2.val v*ppavGNormalized r (d5RowPairIndex n 1) v=_
  have h₀ : ppavNegativeNormalized (ppavIncidenceRaw2 r n hd) r (d5RowPairIndex n 0) v =
      (ppavIncidenceNegative2Representative r n hd).1.val v :=
    congrArg Prod.fst (ppavIncidenceRaw2_normalized r n hd v)
  have h₁ : ppavNegativeNormalized (ppavIncidenceRaw2 r n hd) r (d5RowPairIndex n 1) v =
      (ppavIncidenceNegative2Representative r n hd).2.val v :=
    congrArg Prod.snd (ppavIncidenceRaw2_normalized r n hd v)
  rw [←h₀,←h₁,ppavNegativeNormalized,ppavNegativeNormalized,
    show ppavIncidenceRaw2 r n hd=ppavIncidenceRawBlock r n (ppavIncidenceNormConst2 r n hd)⁻¹ from rfl,
    ppavIncidenceRawBlock_A_diag,ppavIncidenceRawBlock_A_diag,
    ←ppavGNormalized_product,←ppavGNormalized_product]
  ring

end
end TruthMines.Results.WeakSemiregularityObstruction
