module
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonChessboard
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# A Haar price per Wilson plaquette

The constant part of every tensor power of a crossing Boltzmann weight is
retained by link reflection. The centered powers are nonnegative forms.
This permits arbitrary deleted faces in both crossing layers. The count
of deleted faces can then be minimized at a maximizer of the normalized
partition, with no pigeonhole step over orientations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PlaquetteRestoration
open MeasureTheory Finset Real
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}

def tr (x : SUN N) := x.1.trace.re

theorem cont_tr : Continuous (@tr N) := by
  unfold tr
  exact Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)

abbrev Entry (N : ℕ) := Fin N × Fin N × Fin 2

def atom (j : Entry N) (x : SUN N) := cPart j.2.2 (x.1 j.1 j.2.1)
def word {k : ℕ} (f : Fin k → Entry N) (x : SUN N) := ∏ j, atom (f j) x

theorem cont_word {k : ℕ} (f : Fin k → Entry N) : Continuous (word f) := by
  apply continuous_finsetProd
  intro i _
  exact (continuous_cPart _).comp ((continuous_apply _).comp
    ((continuous_apply _).comp continuous_subtype_val))

theorem word_split (k : ℕ) (x y : SUN N) :
    (tr (x*y⁻¹))^k = ∑ f : Fin k → Entry N, word f x * word f y := by
  have h : tr (x*y⁻¹) = ∑ j : Entry N, atom j x * atom j y := by
    simp only [tr, re_trace_mul_inv_eq_sum_cPart, Fintype.sum_prod_type, atom]
  rw [h, Fintype.sum_pow]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

def mu (N k : ℕ) := ∫ x : SUN N, tr x ^ k ∂sunHaar N
def avg {k : ℕ} (f : Fin k → Entry N) := ∫ x : SUN N, word f x ∂sunHaar N

private theorem int_cont {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem avg_word (k : ℕ) (y : SUN N) :
    ∑ f : Fin k → Entry N, avg f * word f y = mu N k := by
  have h := integral_mul_right_eq_self (μ := sunHaar N) (fun x : SUN N => tr x ^ k) y⁻¹
  simp_rw [word_split] at h
  rw [integral_finsetSum (f := fun f x => word f x * word f y) _
    fun f _ => int_cont ((cont_word f).mul continuous_const)] at h
  simp_rw [integral_mul_const] at h
  exact h

theorem avg_sq (N k : ℕ) :
    ∑ f : Fin k → Entry N, avg f * avg f = mu N k := by
  have h := congrArg (fun g : SUN N → ℝ => ∫ x, g x ∂sunHaar N) (funext (avg_word (N := N) k))
  rw [integral_finsetSum (f := fun f x => avg f * word f x) _
    fun f _ => int_cont (continuous_const.mul (cont_word f))] at h
  simp_rw [integral_const_mul] at h
  simpa [avg] using h

theorem center (k : ℕ) (x y : SUN N) :
    tr (x*y⁻¹)^k - mu N k =
      ∑ f : Fin k → Entry N, (word f x - avg f) * (word f y - avg f) := by
  simp_rw [show ∀ f : Fin k → Entry N, (word f x - avg f) * (word f y - avg f) =
    word f x * word f y - avg f * word f x - avg f * word f y + avg f * avg f by
      intro f; ring, sum_add_distrib, sum_sub_distrib]
  rw [avg_word, avg_word, avg_sq, word_split]
  ring

theorem exp_integral {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {F X : α → ℝ} (hF : Continuous F) (hX : Continuous X) (t : ℝ) :
    HasSum (fun k : ℕ => (t^k / k.factorial) * ∫ x, F x * X x ^ k ∂ν)
      (∫ x, F x * Real.exp (t * X x) ∂ν) := by
  have he (x : ℝ) : HasSum (fun k : ℕ => x^k / k.factorial) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  let f (k : ℕ) (x : α) := F x * ((t * X x)^k / k.factorial)
  let g (k : ℕ) (x : α) := |F x| * (|t * X x|^k / k.factorial)
  have hg (x) : HasSum (fun k => g k x) (|F x| * Real.exp |t * X x|) :=
    (he _).mul_left _
  have hs : HasSum (fun k : ℕ => ∫ x, f k x ∂ν)
      (∫ x, F x * Real.exp (t * X x) ∂ν) := by
    refine hasSum_integral_of_dominated_convergence g
      (fun k => (show Continuous (f k) by unfold f; fun_prop).aestronglyMeasurable)
      (fun k => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => (hg x).summable) ?_
      (Filter.Eventually.of_forall fun x => (he _).mul_left _)
    · simp [g, f, abs_mul]
    · simp_rw [fun x => (hg x).tsum_eq]
      exact int_cont (by fun_prop)
  have hf (k : ℕ) : f k = fun x => (t^k / k.factorial) * (F x * X x^k) := by
    funext x
    unfold f
    rw [mul_pow]
    ring
  simp_rw [hf, integral_const_mul] at hs
  exact hs

def z (N : ℕ) (t : ℝ) := ∫ x : SUN N, Real.exp (t * tr x) ∂sunHaar N

theorem z_series (N : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ => (t^k / k.factorial)*mu N k) (z N t) := by
  simpa only [mu, z, one_mul] using exp_integral (sunHaar N) (continuous_const (y := (1:ℝ))) cont_tr t

def face (p : Plaquette4D L) (U : GaugeConfig N L) := tr (plaquetteHolonomy U p)

theorem cont_face (p : Plaquette4D L) : Continuous (face (N := N) p) :=
  cont_tr.comp (continuous_plaquetteHolonomy p)

theorem face_gauge (p : Plaquette4D L) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    face p (gaugeTransform g U) = face p U := by
  unfold face tr
  rw [trace_plaquetteHolonomy_gaugeTransform]

def marks (β : ℝ) (S : Finset (Plaquette4D L)) (U : GaugeConfig N L) : ℝ :=
  ∏ p ∈ S, (z N (β/N) * Real.exp (-(β/N * face p U)))

theorem cont_marks (β : ℝ) (S : Finset (Plaquette4D L)) :
    Continuous (marks (N := N) β S) := by
  unfold marks
  apply continuous_finsetProd
  intro i _
  exact continuous_const.mul (continuous_exp.comp (continuous_const.mul (cont_face i)).neg)

theorem marks_gauge (β : ℝ) (S : Finset (Plaquette4D L))
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    marks β S (gaugeTransform g U) = marks β S U := by
  simp [marks,face_gauge]

def half (M : ℕ) (F : GaugeConfig N L → ℝ) : Prop :=
  ∀ U V, (∀ e, IsLinkPosHalf M e → U e = V e) → F U = F V

def Gi (F : GaugeConfig N L → ℝ) : Prop :=
  ∀ g U, F (gaugeTransform g U) = F U

theorem marks_exp (β : ℝ) (S : Finset (Plaquette4D L)) (U : GaugeConfig N L) :
    marks β S U = z N (β/N)^S.card * Real.exp (-(β/N * ∑ p ∈ S, face p U)) := by
  rw [marks, prod_mul_distrib, prod_const, ← Real.exp_sum, sum_neg_distrib, ← mul_sum]

variable [∀ i, NeZero (L i)]

theorem cut_center (M : ℕ) (S : Finset (Plaquette4D L))
    (hS : ∀ p ∈ S, IsCrossingPlaquette M p) (U : GaugeConfig N L) :
    ∑ p : CrossingPlaqSub M L, (if p.val ∈ S then (1:ℝ) else 0) * face p.val U =
      ∑ p ∈ S, face p U := by
  classical
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  refine sum_bij' (fun p _ => p.val) (fun p hp => ⟨p,hS p hp⟩)
    (fun p hp => (mem_filter.mp hp).2) ?_ (by intros; rfl) (by intros; rfl) (by intros; rfl)
  exact fun p hp => mem_filter.mpr ⟨mem_univ _,hp⟩

theorem z_nonneg (N : ℕ) (t : ℝ) : 0 ≤ z N t :=
  integral_nonneg (fun _ => (exp_pos _).le)

theorem positive_cut (heven : L 0 = 2*M) (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β)
    (S : Finset (Plaquette4D L)) (hS : ∀ p ∈ S, IsCrossingPlaquette M p)
    {ι : Type*} [Fintype ι] (F : ι → GaugeConfig N L → ℝ)
    (hc : ∀ i, Continuous (F i)) (hs : ∀ i, half M (F i))
    (G : GaugeConfig N L → ℝ) (hg : Continuous G) (hi : Gi G)
    (hid : ∀ U : GaugeConfig N L, (∀ e, IsCrossingLink M e → U e = 1) →
      G U = ∑ i, F i (linkReflectConfig U) * F i U) :
    0 ≤ ∫ U, marks β S U * G U ∂wilsonMeasure N L β := by
  classical
  let t (p : CrossingPlaqSub M L) : ℝ := if p.val ∈ S then 1 else 0
  let H : GaugeConfig N L → ℝ := fun U => Real.exp (-(β/N * ∑ p ∈ S, face p U)) * G U
  have hcH : Continuous H :=
    (continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      (fun i _ => cont_face i))).neg).mul hg
  have hgi : Gi H := by intro g U; simp only [H, face_gauge,hi g U]
  have h := wilsonExpectationC_linkReflect_sum_pos heven hM hb
    (show ∀ p, t p ≤ 1 by intro p; unfold t; split <;> norm_num)
    (F := fun i U => (F i U : ℂ))
    (fun i => Complex.continuous_ofReal.comp (hc i))
    (fun i U V h => congrArg Complex.ofReal (hs i U V h))
    (G := fun U => (H U : ℂ)) (Complex.continuous_ofReal.comp hcH)
    (fun g U => congrArg Complex.ofReal (hgi g U)) (by
      intro U h
      unfold H
      rw [hid U h, ← cut_center M S hS U]
      simp only [face,tr,t, Complex.ofReal_mul,Complex.ofReal_sum, Complex.conj_ofReal,
        Complex.star_def])
  rw [wilsonExpectationC_ofReal_eq, Complex.ofReal_re] at h
  have h₀ := h.2
  rw [← integral_wilsonMeasure] at h₀
  simp_rw [marks_exp, mul_assoc]
  rw [integral_const_mul]
  exact mul_nonneg (pow_nonneg (z_nonneg _ _) _) h₀

theorem pair_id (heven : L 0 = 2*M) (hM : 2 ≤ M) (U : GaugeConfig N L)
    (hu : ∀ e, IsCrossingLink M e → U e = 1) :
    pairLinkCfg heven hM (fun i => U i.val.val)
      (fun i => linkReflectConfig U i.val.val) = U := by
  funext e
  by_cases hC : IsCrossingLink M e
  · exact (pairLinkCfg_crossing heven hM _ _ hC).trans (hu e hC).symm
  by_cases hP : IsLinkPosHalf M e
  · exact pairLinkCfg_pos heven hM _ _ hP
  unfold pairLinkCfg
  rw [assembleLinkCfg_neg _ _ _ hC hP, posToNegLinkMeasurableEquiv_apply]
  change (if e.2 = 0 then (linkReflectConfig U (linkReflectPartner e))⁻¹
    else linkReflectConfig U (linkReflectPartner e)) = _
  rw [linkReflectConfig_apply, linkReflectPartner_involutive, linkReflectPartner_snd]
  split <;> simp

theorem cross_power (heven : L 0 = 2*M) (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β)
    (S : Finset (Plaquette4D L)) (hS : ∀ p ∈ S, IsCrossingPlaquette M p)
    (p : Plaquette4D L) (hp : IsCrossingPlaquette M p)
    (F : GaugeConfig N L → ℝ) (hc : Continuous F) (hs : half M F) (hg : Gi F)
    (k : ℕ) :
    0 ≤ ∫ U, marks β S U * (F (linkReflectConfig U) * F U * (face p U^k - mu N k))
      ∂wilsonMeasure N L β := by
  let i := crossPosLink heven hM ⟨p,hp⟩
  let A (f : Fin k → Entry N) (U : GaugeConfig N L) :=
    F U * (word f (U i.val.val) - avg f)
  apply positive_cut heven hM hb S hS A
  · intro f
    exact hc.mul (((cont_word f).comp (show Continuous (fun U : GaugeConfig N L => U i.val.val) from continuous_apply _)).sub continuous_const)
  · intro f U V h
    unfold A
    rw [hs U V h,h _ i.property]
  · exact ((hc.comp continuous_linkReflectConfig).mul hc).mul
      (((cont_face p).pow _).sub continuous_const)
  · intro g U
    simp only [linkReflectConfig_gaugeTransform,hg _ _,face_gauge]
  intro U hU
  have hxy : face p U = tr ((U i.val.val) * (linkReflectConfig U i.val.val)⁻¹) := by
    have h := crossingPlaquette_trace_pairLinkCfg heven hM (fun j => U j.val.val)
      (fun j => linkReflectConfig U j.val.val) ⟨p,hp⟩
    rw [pair_id heven hM U hU] at h
    exact h
  rw [hxy,center,mul_sum]
  apply sum_congr rfl
  intro f _
  unfold A
  ring

theorem restore_one (heven : L 0 = 2*M) (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β)
    (S : Finset (Plaquette4D L)) (hS : ∀ p ∈ S, IsCrossingPlaquette M p)
    (p : Plaquette4D L) (hp : IsCrossingPlaquette M p)
    (F : GaugeConfig N L → ℝ) (hc : Continuous F) (hs : half M F) (hg : Gi F) :
    z N (β/N) * (∫ U, marks β S U * (F (linkReflectConfig U) * F U) ∂wilsonMeasure N L β) ≤
      ∫ U, marks β S U * (F (linkReflectConfig U) * F U) * exp (β/N * face p U)
        ∂wilsonMeasure N L β := by
  let G : GaugeConfig N L → ℝ := fun U => marks β S U * (F (linkReflectConfig U) * F U)
  have hGc : Continuous G := (cont_marks _ _).mul ((hc.comp continuous_linkReflectConfig).mul hc)
  refine hasSum_le (fun k => ?_) ((z_series N (β/N)).mul_right _)
    (exp_integral _ hGc (cont_face p) _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := cross_power heven hM hb S hS p hp F hc hs hg k
  simp_rw [← mul_assoc (marks _ _ _) (F _ * F _), mul_sub] at h
  change 0 ≤ ∫ U, G U * face p U^k - G U * mu N k ∂wilsonMeasure N L β at h
  rw [integral_sub (f := fun U => G U * face p U ^ k) (g := fun U => G U * mu N k)
    (int_cont (hGc.mul ((cont_face p).pow k)))
    (int_cont (hGc.mul continuous_const)), integral_mul_const] at h
  rw [mul_comm (mu N k)]
  exact sub_nonneg.mp h

omit [∀ i, NeZero (L i)] in
theorem z_pos (N : ℕ) (t : ℝ) : 0 < z N t := by
  have hc : Continuous (fun x : SUN N => exp (t * tr x)) :=
    continuous_exp.comp (continuous_const.mul cont_tr)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  refine (exp_pos (t*tr x)).trans_le ?_
  have hi : ∫ _ : SUN N, exp (t*tr x) ∂sunHaar N = exp (t*tr x) := by simp
  rw [← hi]
  exact integral_mono (integrable_const _) (int_cont hc) (fun y => hx (Set.mem_univ y))

def quad (β : ℝ) (S : Finset (Plaquette4D L)) (F G : GaugeConfig N L → ℝ) :=
  ∫ U, marks β S U * (F (linkReflectConfig U) * G U) ∂wilsonMeasure N L β

theorem restore (heven : L 0 = 2*M) (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β)
    (S : Finset (Plaquette4D L)) (hS : ∀ p ∈ S, IsCrossingPlaquette M p)
    (F : GaugeConfig N L → ℝ) (hc : Continuous F) (hs : half M F) (hg : Gi F) :
    quad β S F F ≤ quad β ∅ F F := by
  classical
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | @insert p S hn ih =>
    have he := restore_one heven hM hb (insert p S) hS p (hS p (mem_insert_self _ _)) F hc hs hg
    apply le_trans _ (ih (fun q hq => hS q (mem_insert_of_mem hq)))
    apply le_of_mul_le_mul_left _ (z_pos N (β/N))
    refine he.trans_eq ?_
    rw [quad,← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun U => ?_
    simp only [marks,prod_insert hn,Real.exp_neg]
    field_simp

theorem reflect_fixed (heven : L 0 = 2*M) {p : Plaquette4D L}
    (hp : IsCrossingPlaquette M p) : linkReflectPlaquette p = p := by
  rcases p with ⟨⟨x,i,j⟩,h⟩
  obtain ⟨hi,ht⟩ := hp
  dsimp only at hi ht
  subst i
  rw [linkReflectPlaquette_apply]
  simp only [↓reduceIte]
  have hx : siteReflect x = x := by
    ext r
    by_cases hr : r = 0
    · subst r
      simpa only [siteReflect,Function.update_self] using
        (zmod_neg_eq_self_of_val_zero_or_half heven ht)
    simp [siteReflect, Function.update_of_ne hr]
  rw [hx]

omit [∀ i, NeZero (L i)] in
theorem reflect_twice (U : GaugeConfig N L) :
    linkReflectConfig (linkReflectConfig U) = U := by
  funext e
  rw [linkReflectConfig_apply,linkReflectConfig_apply,linkReflectPartner_involutive,
    linkReflectPartner_snd]
  split <;> simp

theorem quad_symm (heven : L 0 = 2*M) (β : ℝ) (S : Finset (Plaquette4D L))
    (hS : ∀ p ∈ S, IsCrossingPlaquette M p) (F G : GaugeConfig N L → ℝ) :
    quad β S F G = quad β S G F := by
  have h (U : GaugeConfig N L) : marks β S (linkReflectConfig U) = marks β S U := by
    unfold marks
    exact prod_congr rfl (fun p hp => by
      unfold face tr
      rw [plaquetteHolonomy_linkReflectConfig_re_trace, reflect_fixed heven (hS p hp)])
  rw [quad,quad,integral_wilsonMeasure,integral_wilsonMeasure]
  have htr (f : GaugeConfig N L → ℝ) : (wilsonExpectation N L β
      (fun U => f (linkReflectConfig U))) = wilsonExpectation N L β f :=
    (wilsonExpectation_timeShiftConfig β 1 (fun U => f (siteReflectConfig U))).trans
      (wilsonExpectation_comp_siteReflect β _)
  rw [← htr (fun U => marks β S U * (F (linkReflectConfig U) * G U))]
  simp_rw [reflect_twice, h, mul_comm (F _)]

theorem split_cut (heven : L 0 = 2*M) (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β)
    (S : Finset (Plaquette4D L)) (hS : ∀ p ∈ S, IsCrossingPlaquette M p)
    (F G : GaugeConfig N L → ℝ) (hc : Continuous F) (hs : half M F) (hg : Gi F)
    (hc' : Continuous G) (hs' : half M G) (hg' : Gi G) :
    2 * quad β S F G ≤ quad β ∅ F F + quad β ∅ G G := by
  have hD := positive_cut heven hM hb S hS (fun _ : Unit => fun U => F U-G U)
    (fun _ => hc.sub hc') (fun _ U V h => congrArg₂ (· - ·) (hs U V h) (hs' U V h))
    (fun U => (F (linkReflectConfig U)-G (linkReflectConfig U)) * (F U-G U))
    (((hc.sub hc').comp continuous_linkReflectConfig).mul (hc.sub hc'))
    (fun g U => by simp only [linkReflectConfig_gaugeTransform,hg _ _,hg' _ _])
    (fun _ _ => by simp)
  have hA : 0 ≤ quad β S F F - quad β S F G - (quad β S G F - quad β S G G) := by
    unfold quad
    have ci {X Y : GaugeConfig N L → ℝ} (hx : Continuous X) (hy : Continuous Y) :
        Integrable (fun U => marks β S U * (X (linkReflectConfig U) * Y U)) (wilsonMeasure N L β) :=
      int_cont (ν := wilsonMeasure N L β) ((cont_marks β S).mul
        ((hx.comp continuous_linkReflectConfig).mul hy))
    erw [← integral_sub (ci hc hc) (ci hc hc'), ← integral_sub (ci hc' hc) (ci hc' hc'),
      ← integral_sub ((ci hc hc).sub (ci hc hc')) ((ci hc' hc).sub (ci hc' hc'))]
    refine hD.trans_eq ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [Pi.sub_apply]; ring)
  rw [quad_symm heven β S hS G F] at hA
  linarith [restore heven hM hb S hS F hc hs hg,restore heven hM hb S hS G hc' hs' hg']

theorem edge_agreement (heven : L 0 = 2*M) (U V : GaugeConfig N L)
    (h : ∀ e, IsLinkPosHalf M e → U e = V e)
    {p : Plaquette4D L} (hp : IsLinkPosPlaquette M p) :
    face p U = face p V := by
  rcases p with ⟨⟨x,i,j⟩,hij⟩
  have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
  unfold face plaquetteHolonomy
  unfold IsLinkPosPlaquette at hp
  dsimp only at hp ⊢
  have hx : (shiftSite x j) 0 = x 0 := by
    simp [shiftSite,Function.update_of_ne (Ne.symm hj)]
  by_cases hi : i = 0
  · subst i
    simp only [↓reduceIte] at hp
    have hu : ((shiftSite x 0) 0).val = (x 0).val + 1 := by
      rw [show (shiftSite x 0) 0 = ((x 0).val + 1 : ℕ) by
        simp [shiftSite], ZMod.val_natCast_of_lt (by omega)]
    rw [h (x,0),h (shiftSite x 0,j),h (shiftSite x j,0),h (x,j)] <;>
      simp only [IsLinkPosHalf,hj,hx,hu,↓reduceIte] <;> omega
  · have hy : (shiftSite x i) 0 = x 0 := by
      simp [shiftSite,Function.update_of_ne (Ne.symm hi)]
    simp only [hi,↓reduceIte] at hp
    rw [h (x,i),h (shiftSite x i,j),h (shiftSite x j,i),h (x,j)] <;>
      simpa only [IsLinkPosHalf,hj,hi,hx,hy,↓reduceIte] using hp

theorem half_marks (heven : L 0 = 2*M) (β : ℝ) {S : Finset (Plaquette4D L)}
    (hS : ∀ p ∈ S, IsLinkPosPlaquette M p) : half M (marks (N := N) β S) := by
  intro U V h
  exact prod_congr rfl (fun p hp => by rw [edge_agreement heven U V h (hS p hp)])

omit [∀ i, NeZero (L i)] in
theorem pos_off (M : ℕ) {p : Plaquette4D L} (hp : IsLinkPosPlaquette M p) :
    ¬IsCrossingPlaquette M p := by
  rintro ⟨he,hb⟩
  unfold IsLinkPosPlaquette at hp
  simp only [he,↓reduceIte] at hp
  omega

theorem neg_to_pos (heven : L 0 = 2*M) (hM : 2 ≤ M) (p : Plaquette4D L) :
    IsLinkPosPlaquette M (linkReflectPlaquette p) ↔
      ¬IsCrossingPlaquette M p ∧ ¬IsLinkPosPlaquette M p := by
  rcases p with ⟨⟨x,i,j⟩,hij⟩
  have hx := ZMod.val_lt (x 0)
  rcases eq_or_ne i 0 with hi | hi
  · subst i
    simp only [linkReflectPlaquette_apply, IsCrossingPlaquette, IsLinkPosPlaquette,
      ↓reduceIte, true_and, siteReflect, Function.update_self]
    by_cases h : (x 0).val = 0
    · have ht : x 0 = 0 := by rw [← ZMod.natCast_zmod_val (x 0), h,Nat.cast_zero]
      simp [ht]
    rw [zmod_val_neg_of_pos (by omega)]
    omega
  · simp only [linkReflectPlaquette_apply, IsCrossingPlaquette, IsLinkPosPlaquette,
      hi, ↓reduceIte, false_and, not_false_eq_true, true_and,
      linkReflectSite_time_val (by omega : 2 ≤ L 0)]
    split_ifs <;> omega

def rev (L : Fin 4 → ℕ) : Plaquette4D L ≃ Plaquette4D L :=
  ⟨linkReflectPlaquette,linkReflectPlaquette,linkReflectPlaquette_involutive,
    linkReflectPlaquette_involutive⟩

def flip (S : Finset (Plaquette4D L)) := S.map (rev L).toEmbedding

omit [∀ i, NeZero (L i)] in
theorem flip_card (S : Finset (Plaquette4D L)) : (flip S).card = S.card :=
  card_map _

theorem marks_flip (β : ℝ) (S : Finset (Plaquette4D L)) (U : GaugeConfig N L) :
    marks β (flip S) U = marks β S (linkReflectConfig U) := by
  unfold marks flip
  rw [prod_map]
  exact prod_congr rfl (fun p _ => by
    unfold face tr
    rw [plaquetteHolonomy_linkReflectConfig_re_trace]
    rfl)

def weight (N : ℕ) (β : ℝ) (S : Finset (Plaquette4D L)) :=
  ∫ U, marks β S U ∂wilsonMeasure N L β

def doubleMark (S : Finset (Plaquette4D L)) := flip S ∪ S

theorem doubled (heven : L 0 = 2*M) (hM : 2 ≤ M) (β : ℝ)
    {S : Finset (Plaquette4D L)} (hS : ∀ p ∈ S, IsLinkPosPlaquette M p) :
    (doubleMark S).card = 2*S.card ∧
    weight N β (doubleMark S) =
      quad β ∅ (marks (N := N) β S) (marks β S) := by
  have h : Disjoint (flip S) S := by
    refine disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hp
    exact ((neg_to_pos heven hM j).mp (hS _ hp')).2 (hS j hj)
  constructor
  · rw [doubleMark,card_union_of_disjoint h,flip_card,two_mul]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    rw [doubleMark,show marks β (flip S ∪ S) U = marks β (flip S) U * marks β S U
      from prod_union h,marks_flip]
    simp [marks]

/-- An extremal mask has maximal normalized mass, and among those masks
it has the smallest cardinality. -/
def optimal (N : ℕ) (β : ℝ) (S : Finset (Plaquette4D L)) : Prop :=
  (∀ T : Finset (Plaquette4D L), weight N β T ≤ weight N β S) ∧
  (∀ T : Finset (Plaquette4D L), weight N β S ≤ weight N β T → S.card ≤ T.card)

theorem exists_optimal (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (β : ℝ) :
    ∃ S : Finset (Plaquette4D L), optimal N β S := by
  classical
  let U : Finset (Finset (Plaquette4D L)) := univ
  have hu (T) : T ∈ U := mem_univ _
  obtain ⟨S,_,hS⟩ := exists_max_image U (weight N β) ⟨∅,hu _⟩
  let P (T : Finset (Plaquette4D L)) := weight N β S ≤ weight N β T
  obtain ⟨A,hA,ha⟩ := exists_min_image (U.filter P) Finset.card
    ⟨S,mem_filter.mpr ⟨hu _,le_rfl⟩⟩
  have h := (mem_filter.mp hA).2
  exact ⟨A,fun T => (hS T (hu T)).trans h,fun T ht =>
    ha T (mem_filter.mpr ⟨hu _, le_trans h ht⟩)⟩

omit [∀ i, NeZero (L i)] in
theorem marks_split (β : ℝ) (S : Finset (Plaquette4D L)) (U : GaugeConfig N L)
    (f : Plaquette4D L → Prop) [DecidablePred f] :
    marks β S U = marks β (S.filter f) U * marks β (S.filter (fun p => ¬f p)) U :=
  (prod_filter_mul_prod_filter_not S f _).symm

theorem optimal_no_cross (heven : L 0 = 2*M) (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β)
    {S : Finset (Plaquette4D L)} (hm : optimal N β S) :
    ∀ p ∈ S, ¬ IsCrossingPlaquette M p := by
  classical
  let A := S.filter (IsCrossingPlaquette M)
  let B := S.filter (fun p => ¬ IsCrossingPlaquette M p)
  let P := B.filter (IsLinkPosPlaquette M)
  let D := B.filter (fun p => ¬ IsLinkPosPlaquette M p)
  let T := flip D
  have hp : ∀ p ∈ P, IsLinkPosPlaquette M p := fun _ h => (mem_filter.mp h).2
  have ht : ∀ p ∈ T, IsLinkPosPlaquette M p := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := mem_map.mp h
    obtain ⟨hq₁,hq₂⟩ := mem_filter.mp hq
    exact (neg_to_pos heven hM q).mpr ⟨(mem_filter.mp hq₁).2, hq₂⟩
  have ha : ∀ p ∈ A, IsCrossingPlaquette M p := fun _ h => (mem_filter.mp h).2
  have hq : weight N β S = quad (N := N) β A (marks β T) (marks β P) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    rw [marks_split β S U (IsCrossingPlaquette M)]
    change marks β A U * marks β B U = _
    rw [marks_split β B U (IsLinkPosPlaquette M)]
    change marks β A U * (marks β P U * marks β D U) =
      marks β A U * (marks β (flip D) (linkReflectConfig U) * marks β P U)
    rw [marks_flip, reflect_twice, mul_comm (marks β D U)]
  have h₁ := split_cut (N := N) heven hM hb A ha (marks β T) (marks β P)
    (cont_marks _ _) (half_marks heven _ ht) (marks_gauge _ _)
    (cont_marks _ _) (half_marks heven _ hp) (marks_gauge _ _)
  obtain ⟨hpt,hp'⟩ := doubled (N := N) heven hM β hp
  obtain ⟨htt,ht'⟩ := doubled (N := N) heven hM β ht
  rw [← hq,← ht',← hp'] at h₁
  have hm₁ := hm.2 (doubleMark P) (by linarith [hm.1 (doubleMark T)])
  have hm₂ := hm.2 (doubleMark T) (by linarith [hm.1 (doubleMark P)])
  have hu : A.card + B.card = S.card :=
    card_filter_add_card_filter_not (IsCrossingPlaquette M)
  have hv : P.card + D.card = B.card :=
    card_filter_add_card_filter_not (IsLinkPosPlaquette M)
  have hw : T.card = D.card := flip_card _
  intro p h hpc
  have : 0 < A.card := card_pos.mpr ⟨p, mem_filter.mpr ⟨h,hpc⟩⟩
  omega

def move (t : ZMod (L 0)) : Plaquette4D L ≃ Plaquette4D L where
  toFun p := ⟨(timeShiftSite t p.val.1,p.val.2),p.property⟩
  invFun p := ⟨(timeShiftSite (-t) p.val.1,p.val.2),p.property⟩
  left_inv p := by ext1; simp [timeShiftSite_add,timeShiftSite_zero]
  right_inv p := by ext1; simp [timeShiftSite_add,timeShiftSite_zero]

theorem weight_move (t : ZMod (L 0)) (N : ℕ) (β : ℝ) (S : Finset (Plaquette4D L)) :
    weight N β (S.map (move t).toEmbedding) = weight N β S := by
  rw [weight,weight,integral_wilsonMeasure,integral_wilsonMeasure,
    ← wilsonExpectation_timeShiftConfig β t (marks β S)]
  congr 1
  funext U
  unfold marks
  rw [prod_map]
  refine prod_congr rfl fun p _ => ?_
  unfold face plaquetteHolonomy
  simp only [timeShiftConfig_apply,timeShiftSite_shiftSite]
  rfl

theorem weight_turn (σ : Equiv.Perm (Fin 4)) (N : ℕ) (β : ℝ)
    (S : Finset (Plaquette4D L)) :
    weight N β (S.map (spacetimePlaquetteEquiv σ L).toEmbedding) = weight N β S := by
  rw [weight,weight,integral_wilsonMeasure,integral_wilsonMeasure,
    ← wilsonExpectation_pullSpacetimePerm N σ L β (marks β S)]
  congr 1
  funext U
  unfold marks
  rw [prod_map]
  refine prod_congr rfl fun p _ => ?_
  unfold face tr
  rw [plaquetteHolonomy_pullSpacetimePerm_re_trace]
  rfl

theorem transport {L' : Fin 4 → ℕ} [∀ i, NeZero (L' i)]
    (e : Plaquette4D L ≃ Plaquette4D L') {β : ℝ}
    (he : ∀ S, weight N β (S.map e.toEmbedding) = weight N β S)
    {S : Finset (Plaquette4D L)} (hm : optimal N β S) :
    optimal N β (S.map e.toEmbedding) := by
  constructor
  · intro U
    obtain ⟨T,rfl⟩ := e.finsetCongr.surjective U
    rw [Equiv.finsetCongr_apply, he, he]
    exact hm.1 T
  · intro U h
    obtain ⟨T,rfl⟩ := e.finsetCongr.surjective U
    rw [Equiv.finsetCongr_apply,he,he] at h
    rw [Equiv.finsetCongr_apply,card_map,card_map]
    exact hm.2 T h

theorem optimal_empty (hl : ∀ i, ∃ m : ℕ, 2 ≤ m ∧ L i = 2*m)
    {β : ℝ} (hb : 0 ≤ β) {S : Finset (Plaquette4D L)} (hm : optimal N β S) :
    S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  let σ : Equiv.Perm (Fin 4) := Equiv.swap p.val.2.1 0
  let e := spacetimePlaquetteEquiv σ L
  have he := transport e (weight_turn σ N β) hm
  let t := -((e p).val.1 0)
  have h' := transport (move t) (weight_move t N β) he
  obtain ⟨m,h2,hL⟩ := hl (σ.symm 0)
  have hl' : spacetimePermDim σ L 0 = 2*m := hL
  refine optimal_no_cross hl' h2 hb h' (move t (e p))
    (mem_map.mpr ⟨e p,mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩) ?_
  constructor
  · change min (σ p.val.2.1) (σ p.val.2.2) = 0
    exact (min_eq_left (by simp [σ])).trans (Equiv.swap_apply_left _ _)
  · left
    change ((timeShiftSite t (e p).val.1) 0).val = 0
    simp [t,timeShiftSite]

theorem weight_le_one (hl : ∀ i, ∃ m : ℕ, 2 ≤ m ∧ L i = 2*m)
    (N : ℕ) {β : ℝ} (hb : 0 ≤ β) (S : Finset (Plaquette4D L)) :
    weight N β S ≤ 1 := by
  obtain ⟨A,hA⟩ := exists_optimal N L β
  have h := hA.1 S
  rw [optimal_empty hl hb hA] at h
  simpa only [weight, marks, prod_empty, integral_const, probReal_univ, one_smul] using h

def action (S : Finset (Plaquette4D L)) (U : GaugeConfig N L) :=
  ∑ p ∈ S, (1 - face p U / N)

def price (N : ℕ) (β : ℝ) := Real.exp β / z N (β/N)

theorem price_pos (N : ℕ) (β : ℝ) : 0 < price N β := div_pos (exp_pos _) (z_pos _ _)

omit [∀ i, NeZero (L i)] in
theorem action_marks (β : ℝ) (S : Finset (Plaquette4D L)) (U : GaugeConfig N L) :
    Real.exp (β * action S U) = price N β ^ S.card * marks β S U := by
  rw [action,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,
    marks_exp,price,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (z_pos N _).ne'),
    ← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

theorem joint_exponential_moment (hl : ∀ i, ∃ m : ℕ, 2 ≤ m ∧ L i = 2*m)
    (N : ℕ) {β : ℝ} (hb : 0 ≤ β) (S : Finset (Plaquette4D L)) :
    ∫ U, Real.exp (β * action S U) ∂wilsonMeasure N L β ≤ price N β ^ S.card := by
  simp_rw [action_marks, integral_const_mul]
  exact mul_le_of_le_one_right (pow_nonneg (price_pos N β).le _) (weight_le_one hl N hb S)

/-- No dilution by orientation or spacing. Only the indicated plaquettes
are charged and the coefficient of the action is the full Wilson coupling. -/
theorem joint_action_tail (hl : ∀ i, ∃ m : ℕ, 2 ≤ m ∧ L i = 2*m)
    (N : ℕ) {β : ℝ} (hb : 0 ≤ β) (S : Finset (Plaquette4D L)) (s : ℝ) :
    (wilsonMeasure N L β).real {U | s ≤ action S U} ≤
      Real.exp (-(β*s)) * price N β ^ S.card := by
  let f (U : GaugeConfig N L) := Real.exp (β * action S U)
  have hc : Continuous f := by
    unfold f
    simp_rw [action_marks]
    exact continuous_const.mul (cont_marks _ _)
  have hi : Integrable f (wilsonMeasure N L β) := int_cont hc
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)) hi (Real.exp (β*s))
  rw [Real.exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _),mul_comm]
  refine le_trans ?_ (le_trans ht (joint_exponential_moment hl N hb S))
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact measureReal_mono (fun _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hb))

theorem specified_bad_faces (hl : ∀ i, ∃ m : ℕ, 2 ≤ m ∧ L i = 2*m)
    (N : ℕ) {β : ℝ} (hb : 0 ≤ β) (S : Finset (Plaquette4D L)) (δ : ℝ) :
    (wilsonMeasure N L β).real {U | ∀ p ∈ S, δ ≤ 1 - face p U / N} ≤
      (Real.exp (-(β*δ)) * price N β) ^ S.card := by
  rw [mul_pow,← Real.exp_nat_mul,show (S.card:ℝ) * -(β*δ) = -(β*((S.card:ℝ)*δ)) by ring]
  refine le_trans ?_ (joint_action_tail hl N hb S _)
  refine measureReal_mono ?_
  intro U h
  change (S.card:ℝ)*δ ≤ action S U
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

end PlaquetteRestoration

