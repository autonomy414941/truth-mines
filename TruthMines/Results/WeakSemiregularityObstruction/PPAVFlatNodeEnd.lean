module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatDeckCohomology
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


private abbrev FlatMatB := Matrix (Fin 6) (Fin 6) ℂ

private abbrev ppavFlatBEquivariant (B:PV→FlatMatB) : Prop :=
  ∀ (v:PV) (L:LL),B (v+ppavZCoord L.val)*ppavJ6 L=ppavJ6 L*B v

/-- The genuine node gauge transports the unnormalized rectangular
derivative to its weighted scalar derivative on arbitrary smooth forms. -/
private theorem ppavBSection_D_value (B:PV→FlatMatB)
    (hs:∀ r s,ContDiff ℝ ∞ (fun v=>B v r s)) (he:ppavFlatBEquivariant B)
    (r s:Fin 6) (a:Fin 3) (v:PV) :
    (D 0 (ppavBWeight r s) a (ppavBSection B hs he r s)).val v =
      ppavBGauge r s v * ppavRectMatrixD a B v r s := by
  rw [ppavFixedRectD_apply]
  change d5RectD a (fun v=>ppavBGauge r s v*B v r s) v+
    (2*(Real.pi:ℂ)*((0:ℤ):ℂ)*(d5RectY v a:ℂ)+ppavBWeight r s a)*(ppavBGauge r s v*B v r s)=_
  rw [d5RectD_mul a ((ppavBGauge_smooth r s).differentiable (by simp) v)
    ((hs r s).differentiable (by simp) v),ppavBGauge_D]
  simp only [Int.cast_zero,mul_zero,zero_add]
  change _=ppavBGauge r s v*d5RectD a (fun v=>B v r s) v
  ring

private theorem ppavBGauge_diag (r:Fin 6) (v:PV):ppavBGauge r r v=1 := by
  unfold ppavBGauge
  rw [mul_inv_cancel₀ (d5FlatNodeGauge_nonzero _ _ _)]

private theorem ppavBWeight_diag (r:Fin 6):ppavBWeight r r=0 := by
  funext a;simp [ppavBWeight]

private def ppavBFromRect (f:Fin 6→Fin 6→M₀) (v:PV) : FlatMatB :=
  fun r s=>(ppavBGauge r s v)⁻¹*(f r s).val v

private theorem ppavBFromRect_smooth (f:Fin 6→Fin 6→M₀) (r s:Fin 6):
    ContDiff ℝ ∞ (fun v=>ppavBFromRect f v r s) :=
  ((ppavBGauge_smooth r s).inv (ppavBGauge_ne r s)).mul (f r s).property.1

private theorem ppavBGauge_translate_mul (r s:Fin 6) (L:LL) (v:PV):
    ppavBGauge r s (v+ppavZCoord L.val)*
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L)=
    Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB s L)*ppavBGauge r s v := by
  unfold ppavBGauge
  rw [ppavFlatNodeGauge_translation,ppavFlatNodeGauge_translation,mul_inv]
  let k:=Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L)
  have hk:k≠0:=Complex.exp_ne_zero _
  change _ * ((k)⁻¹ * _) * k = _
  calc
    _ = Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB s L)*
      (d5FlatNodeGauge s 0 v*(d5FlatNodeGauge r 0 v)⁻¹)*(k⁻¹*k) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hk,mul_one]

private theorem ppavBFromRect_equivariant (f:Fin 6→Fin 6→M₀)
    (hf:∀ r s (L:LL) v,(f r s).val (v+ppavZCoord L.val)=(f r s).val v):
    ppavFlatBEquivariant (ppavBFromRect f) := by
  intro v L
  ext r s
  rw [ppavJ6,Matrix.mul_diagonal,Matrix.diagonal_mul]
  let t:=v+ppavZCoord L.val
  change (ppavBGauge r s t)⁻¹*(f r s).val t*
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB s L)=
    Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L)*
      ((ppavBGauge r s v)⁻¹*(f r s).val v)
  have h:=ppavBGauge_translate_mul r s L v
  change ppavBGauge r s t*_ = _*ppavBGauge r s v at h
  rw [show (f r s).val t=(f r s).val v from hf r s L v]
  apply mul_left_cancel₀ (mul_ne_zero (ppavBGauge_ne r s t) (ppavBGauge_ne r s v))
  calc
    _ = ppavBGauge r s v*(f r s).val v*
        Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB s L) := by
      field_simp [ppavBGauge_ne]
    _ = (ppavBGauge r s t*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*ppavNodeEB r L))*
        (f r s).val v := by rw [h];ring
    _ = _ := by field_simp [ppavBGauge_ne]

private theorem ppavBFromRect_D_value (f:Fin 6→Fin 6→M₀)
    (r s:Fin 6) (a:Fin 3) (v:PV) :
    ppavBGauge r s v*ppavRectMatrixD a (ppavBFromRect f) v r s =
      (D 0 (ppavBWeight r s) a (f r s)).val v := by
  have he:(fun v=>ppavBGauge r s v*ppavBFromRect f v r s)=(f r s).val:=by
    funext v
    change ppavBGauge r s v*((ppavBGauge r s v)⁻¹*(f r s).val v)=_
    rw [←mul_assoc,mul_inv_cancel₀ (ppavBGauge_ne r s v),one_mul]
  have h:=d5RectD_mul a ((ppavBGauge_smooth r s).differentiable (by simp) v)
    ((ppavBFromRect_smooth f r s).differentiable (by simp) v)
  rw [he,ppavBGauge_D] at h
  rw [ppavFixedRectD_apply]
  have hv:=congrFun he v
  change ppavBGauge r s v*d5RectD a (fun w=>ppavBFromRect f w r s) v =
    d5RectD a (f r s).val v+(2*(Real.pi:ℂ)*((0:ℤ):ℂ)*(d5RectY v a:ℂ)+
      ppavBWeight r s a)*(f r s).val v
  simp only [Int.cast_zero,mul_zero,zero_add]
  rw [←hv]
  linear_combination -h

/-- Full degree-one representatives of each genuine flat node
endomorphism: all off-diagonal classes vanish, and diagonal classes
are constant. The primitive obeys the original transition equations. -/
private theorem ppavFlatB_rep_one (u:Fin 3→PV→FlatMatB)
    (hs:∀ a r s,ContDiff ℝ ∞ (fun v=>u a v r s))
    (he:∀ a,ppavFlatBEquivariant (u a))
    (hc:∀ a b v,ppavRectMatrixD a (u b) v=ppavRectMatrixD b (u a) v) :
    ∃ w:PV→FlatMatB,(∀ r s,ContDiff ℝ ∞ (fun v=>w v r s)) ∧
      ppavFlatBEquivariant w ∧
      ∀ a v,u a v-ppavRectMatrixD a w v=
        Matrix.diagonal (fun r=>ppavTraceMean 0 1 2 (ppavBSection (u a) (hs a) (he a) r r)) := by
  let f r s a:=ppavBSection (u a) (hs a) (he a) r s
  have hf (r s:Fin 6) (a b:Fin 3):
      D 0 (ppavBWeight r s) a (f r s b)=D 0 (ppavBWeight r s) b (f r s a) := by
    apply Subtype.ext;funext v
    dsimp only [f]
    rw [ppavBSection_D_value,ppavBSection_D_value,hc]
  have hp (r s:Fin 6) (a:Fin 3) (L:LL) (v:PV):
      (f r s a).val (v+ppavZCoord L.val)=(f r s a).val v:=
    ppavBNormalized_translation (u a) (he a) r s L v
  have H (r s:Fin 6):∃ w:M₀,(∀ (L:LL) v,w.val (v+ppavZCoord L.val)=w.val v) ∧
      ∀ a,f r s a-D 0 (ppavBWeight r s) a w=
        ppavTraceConst (if r=s then ppavTraceMean 0 1 2 (f r s a) else 0) := by
    by_cases hrs:r=s
    · subst s
      have hfc:=hf r r
      rw [ppavBWeight_diag] at hfc ⊢
      obtain ⟨w,hw,hdiff⟩:=ppavFlatCharacter_const_rep_one (fun _=>1) rfl
        (fun _ _=>by simp) (fun _=>rfl) (fun _=>rfl) (f r r) hfc
        (fun a=>(ppavTrivialFlatDeck_fixed (f r r a)).mpr (hp r r a))
      exact ⟨w,(ppavTrivialFlatDeck_fixed w).mp hw,fun a=>by simpa using hdiff a⟩
    · obtain ⟨w,hw,hdiff⟩:=ppavBFlatOffdiag_exact_one r s hrs (f r s) (hf r s) (hp r s)
      exact ⟨w,hw,fun a=>by rw [hdiff,sub_self,ite_eq_right hrs];rfl⟩
  choose W HW Hdiff using H
  refine ⟨ppavBFromRect W,ppavBFromRect_smooth W,ppavBFromRect_equivariant W HW,
    fun a v=>?_⟩
  ext r s
  rw [Matrix.sub_apply,Matrix.diagonal_apply]
  have h:=congrArg (fun x:M₀=>x.val v) (Hdiff r s a)
  change ppavBGauge r s v*u a v r s-(D 0 (ppavBWeight r s) a (W r s)).val v=
    (if r=s then ppavTraceMean 0 1 2 (f r s a) else 0) at h
  rw [←ppavBFromRect_D_value] at h
  by_cases hrs:r=s
  · subst s
    rw [ppavBGauge_diag,one_mul,one_mul,ite_eq_left rfl] at h
    simpa using h
  · rw [ite_eq_right hrs] at h ⊢
    rw [←mul_sub] at h
    exact (mul_eq_zero.mp h).resolve_left (ppavBGauge_ne r s v)

private theorem ppavFlatB_rep_two (u:Fin 3→Fin 3→PV→FlatMatB)
    (hs:∀ a b r s,ContDiff ℝ ∞ (fun v=>u a b v r s))
    (he:∀ a b,ppavFlatBEquivariant (u a b))
    (hd:∀ a v,u a a v=0) (ha:∀ a b v,u a b v= -u b a v)
    (hc:∀ a b c v,ppavRectMatrixD a (u b c) v-ppavRectMatrixD b (u a c) v+
      ppavRectMatrixD c (u a b) v=0) :
    ∃ w:Fin 3→PV→FlatMatB,(∀ a r s,ContDiff ℝ ∞ (fun v=>w a v r s)) ∧
      (∀ a,ppavFlatBEquivariant (w a)) ∧
      ∀ a b v,u a b v-(ppavRectMatrixD a (w b) v-ppavRectMatrixD b (w a) v)=
        Matrix.diagonal (fun r=>ppavTraceMean 0 1 2 (ppavBSection (u a b) (hs a b) (he a b) r r)) := by
  let f r s a b:=ppavBSection (u a b) (hs a b) (he a b) r s
  have hd' (r s:Fin 6) (a:Fin 3):f r s a a=0:=by
    apply Subtype.ext;funext v
    change ppavBGauge r s v*u a a v r s=0
    rw [hd,Matrix.zero_apply,mul_zero]
  have ha' (r s:Fin 6) (a b:Fin 3):f r s a b= -f r s b a:=by
    apply Subtype.ext;funext v
    change ppavBGauge r s v*u a b v r s = -(ppavBGauge r s v*u b a v r s)
    rw [ha,Matrix.neg_apply,mul_neg]
  have hf (r s:Fin 6):ppavRectClosed2 0 (ppavBWeight r s) (f r s):=by
    intro a b c
    apply Subtype.ext;funext v
    change (D 0 (ppavBWeight r s) a (f r s b c)).val v-
      (D 0 (ppavBWeight r s) b (f r s a c)).val v+
      (D 0 (ppavBWeight r s) c (f r s a b)).val v=0
    dsimp only [f]
    rw [ppavBSection_D_value,ppavBSection_D_value,ppavBSection_D_value,←mul_sub,←mul_add]
    have hh:=congrArg (fun mat:FlatMatB=>mat r s) (hc a b c v)
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.zero_apply] at hh
    rw [hh,mul_zero]
  have hp (r s:Fin 6) (a b:Fin 3) (L:LL) (v:PV):
      (f r s a b).val (v+ppavZCoord L.val)=(f r s a b).val v:=
    ppavBNormalized_translation (u a b) (he a b) r s L v
  have H (r s:Fin 6):∃ w:Fin 3→M₀,(∀ a (L:LL) v,(w a).val (v+ppavZCoord L.val)=(w a).val v) ∧
      ∀ a b,f r s a b-ppavRectBoundary2 0 (ppavBWeight r s) w a b=
        ppavTraceConst (if r=s then ppavTraceMean 0 1 2 (f r s a b) else 0) := by
    by_cases hrs:r=s
    · subst s
      have hfc:=hf r r
      rw [ppavBWeight_diag] at hfc ⊢
      obtain ⟨w,hw,hdiff⟩:=ppavFlatCharacter_const_rep_two (fun _=>1) rfl
        (fun _ _=>by simp) (fun _=>rfl) (fun _=>rfl) (f r r) (hd' r r) (ha' r r) hfc
        (fun a b=>(ppavTrivialFlatDeck_fixed (f r r a b)).mpr (hp r r a b))
      exact ⟨w,fun a=>(ppavTrivialFlatDeck_fixed (w a)).mp (hw a),fun a b=>by simpa using hdiff a b⟩
    · obtain ⟨w,hw,hdiff⟩:=ppavBFlatOffdiag_exact_two r s hrs (f r s) (hd' r s) (ha' r s) (hf r s) (hp r s)
      exact ⟨w,hw,fun a b=>by rw [hdiff,sub_self,ite_eq_right hrs];rfl⟩
  choose W HW Hdiff using H
  refine ⟨fun a=>ppavBFromRect (fun r s=>W r s a),
    fun a=>ppavBFromRect_smooth (fun r s=>W r s a),
    fun a=>ppavBFromRect_equivariant (fun r s=>W r s a) (fun r s L v=>HW r s a L v),
    fun a b v=>?_⟩
  ext r s
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.diagonal_apply]
  have h:=congrArg (fun x:M₀=>x.val v) (Hdiff r s a b)
  change ppavBGauge r s v*u a b v r s-
    ((D 0 (ppavBWeight r s) a (W r s b)).val v-(D 0 (ppavBWeight r s) b (W r s a)).val v)=
    (if r=s then ppavTraceMean 0 1 2 (f r s a b) else 0) at h
  have h1:=ppavBFromRect_D_value (fun r s=>W r s b) r s a v
  have h2:=ppavBFromRect_D_value (fun r s=>W r s a) r s b v
  rw [←h1,←h2] at h
  by_cases hrs:r=s
  · subst s
    simp only [ppavBGauge_diag,one_mul,ite_eq_left rfl] at h
    simpa using h
  · rw [ite_eq_right hrs] at h ⊢
    rw [←mul_sub,←mul_sub] at h
    exact (mul_eq_zero.mp h).resolve_left (ppavBGauge_ne r s v)

end
end TruthMines.Results.WeakSemiregularityObstruction
