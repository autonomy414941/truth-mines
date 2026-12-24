module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.StageBounds
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NativeRealPackets

/-! The actual first complex center coefficient and its uniform common-cutoff estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry
variable {F : ScalarFamily}

def anchoredGap (h : ReflectedOSTimeData F) (u v : ℝ≥0 → Hilb h) (a : ℝ≥0) (z : ℂ) : ℂ :=
  inner ℂ (u a) (intrinsicHol h (z-2*realComplex a) (v a))

private theorem recenter_two {h : ReflectedOSTimeData F} (u v : Hilb h) (s t : ℝ≥0)
    {z : ℂ} (hz : z ∈ closedHalf) :
    inner ℂ u (intrinsicHol h (realComplex s+z+realComplex t) v) =
      inner ℂ (intrinsicT_reflected h s u) (intrinsicHol h z (intrinsicT_reflected h t v)) := by
  have ht : realComplex t ∈ closedHalf := t.property
  have hs : realComplex s ∈ closedHalf := s.property
  have htZ : realComplex s+z ∈ closedHalf := add_nonneg s.property hz
  have hS := (intrinsicHol_semigroup h).2.1
  simp only [hS _ htZ _ ht,hS _ hs _ hz,intrinsicHol_real,mul_apply_eq_comp]
  exact ((intrinsicT_isPositive_reflected h s).isSymmetric u (intrinsicHol h z (intrinsicT_reflected h t v))).symm

/-- Changing both positive anchors does not change the analytic gap
as soon as the actual Euclidean time advance transports the states. -/
theorem anchoredGap_eq_of_le (h : ReflectedOSTimeData F) (u v : ℝ≥0 → Hilb h)
    (hu : ∀ a t : ℝ≥0, 0 < a → u (a+t) = intrinsicT_reflected h t (u a))
    (hv : ∀ a t : ℝ≥0, 0 < a → v (a+t) = intrinsicT_reflected h t (v a))
    {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) {z : ℂ} (hz : 2*(b:ℝ) ≤ z.re) :
    anchoredGap h u v a z = anchoredGap h u v b z := by
  let t := b-a
  have ht : a+t=b := by exact add_tsub_cancel_of_le hab
  have hU : u b = intrinsicT_reflected h t (u a) := ht ▸ hu a t ha
  have hV : v b = intrinsicT_reflected h t (v a) := ht ▸ hv a t ha
  have hz' : z-2*realComplex b ∈ closedHalf := by
    change 0 ≤ (z-2*realComplex b).re
    simpa [realComplex] using (sub_nonneg.mpr hz)
  have ht' : (realComplex a)+(realComplex t) = realComplex b := by
    simpa only [realComplex,NNReal.coe_add,Complex.ofReal_add] using
      congrArg realComplex ht
  have he : z-2*realComplex a =
      realComplex t+(z-2*realComplex b)+realComplex t := by
    rw [← ht']
    ring
  rw [anchoredGap,anchoredGap,hU,hV,he,recenter_two _ _ t t hz']

def chosenAnchor (z : ℂ) : ℝ≥0 := Real.toNNReal (z.re/4)

theorem chosenAnchor_pos {z : ℂ} (hz : 0 < z.re) : 0 < chosenAnchor z := by
  rw [chosenAnchor,Real.toNNReal_pos]
  positivity

theorem chosenAnchor_valid {z : ℂ} (hz : 0 < z.re) :
    2*(chosenAnchor z:ℝ) < z.re := by
  rw [chosenAnchor,Real.coe_toNNReal _ (by positivity)]
  linarith

def fullGap (h : ReflectedOSTimeData F) (u v : ℝ≥0 → Hilb h) (z : ℂ) : ℂ :=
  anchoredGap h u v (chosenAnchor z) z

theorem fullGap_eq_of_anchor (h : ReflectedOSTimeData F) (u v : ℝ≥0 → Hilb h)
    (hu : ∀ a t : ℝ≥0, 0 < a → u (a+t) = intrinsicT_reflected h t (u a))
    (hv : ∀ a t : ℝ≥0, 0 < a → v (a+t) = intrinsicT_reflected h t (v a))
    {a : ℝ≥0} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re)
    (hza : 2*(a:ℝ) ≤ z.re) :
    fullGap h u v z = anchoredGap h u v a z := by
  unfold fullGap
  rcases le_total (chosenAnchor z) a with hc | hc
  · exact anchoredGap_eq_of_le h u v hu hv (chosenAnchor_pos hz) hc hza
  · exact (anchoredGap_eq_of_le h u v hu hv ha hc (chosenAnchor_valid hz).le).symm

/-- The two positive native anchors need not be equal. The same actual
full cut coefficient is obtained with the sum of their anchoring times
and any central complex displacement in the closed half-plane. -/
theorem fullGap_two_anchors (h : ReflectedOSTimeData F) (u v : ℝ≥0→Hilb h)
    (hu : ∀ a t : ℝ≥0,0<a → u (a+t)=intrinsicT_reflected h t (u a))
    (hv : ∀ a t : ℝ≥0,0<a → v (a+t)=intrinsicT_reflected h t (v a))
    {a b : ℝ≥0} (ha : 0<a) (hb : 0<b) {z : ℂ} (hz : z∈closedHalf) :
    fullGap h u v (realComplex a+realComplex b+z)=inner ℂ (u a) (intrinsicHol h z (v b)) := by
  let c := min a b
  let s := a-c
  let t := b-c
  have hc : 0<c := lt_min ha hb
  have hca : c≤a := min_le_left _ _
  have hcb : c≤b := min_le_right _ _
  have hs : c+s=a := add_tsub_cancel_of_le hca
  have ht : c+t=b := add_tsub_cancel_of_le hcb
  have hac : 0<(realComplex a+realComplex b+z).re := by
    change 0≤z.re at hz
    simp only [realComplex,Complex.add_re,Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg (add_pos ha hb) hz
  have hcc : 2*(c:ℝ)≤(realComplex a+realComplex b+z).re := by
    change 0≤z.re at hz
    simp only [realComplex,Complex.add_re,Complex.ofReal_re]
    have hca' : (c:ℝ)≤a := hca
    have hcb' : (c:ℝ)≤b := hcb
    linarith
  rw [fullGap_eq_of_anchor h u v hu hv hc hac hcc,anchoredGap]
  have hAs : realComplex c+realComplex s=realComplex a := by
    simpa only [realComplex,NNReal.coe_add,Complex.ofReal_add] using congrArg realComplex hs
  have hBs : realComplex c+realComplex t=realComplex b := by
    simpa only [realComplex,NNReal.coe_add,Complex.ofReal_add] using congrArg realComplex ht
  have hEq : realComplex a+realComplex b+z-2*realComplex c=realComplex s+z+realComplex t := by
    rw [←hAs,←hBs]; ring
  rw [hEq,recenter_two _ _ s t hz]
  rw [←hu c s hc,←hv c t hc,hs,ht]

/-- The actual gap is holomorphic on the full right half-plane. The
chosen anchor itself is not holomorphic; use a fixed allowable anchor
on each neighborhood and the proved physical covariance. -/
theorem fullGap_holomorphic (h : ReflectedOSTimeData F) (u v : ℝ≥0 → Hilb h)
    (hu : ∀ a t : ℝ≥0, 0 < a → u (a+t) = intrinsicT_reflected h t (u a))
    (hv : ∀ a t : ℝ≥0, 0 < a → v (a+t) = intrinsicT_reflected h t (v a)) :
    DifferentiableOn ℂ (fullGap h u v) openHalf := by
  intro z hz
  let a := chosenAnchor z
  have hz₀ : 0 < z.re := hz
  have ha : 0 < a := chosenAnchor_pos hz₀
  have hza : 2*(a:ℝ) < z.re := chosenAnchor_valid hz₀
  have hShift : z-2*realComplex a ∈ openHalf := by
    change 0 < (z-2*realComplex a).re
    simpa [realComplex] using (sub_pos.mpr hza)
  have hp : DifferentiableAt ℂ (fun z : ℂ => z-2*realComplex a) z :=
    by fun_prop
  have hHol : DifferentiableOn ℂ (fun w => intrinsicHol h w (v a)) openHalf :=
    evolution_orbit_hol (intrinsicT_reflected h 1) (intrinsicT_isPositive_reflected h 1) (intrinsicT_norm_reflected h 1) _
  have hs : DifferentiableAt ℂ (fun w => intrinsicHol h w (v a)) (z-2*realComplex a) :=
    hHol.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hShift)
  have hOrbit : DifferentiableAt ℂ (fun w => intrinsicHol h (w-2*realComplex a) (v a)) z :=
    DifferentiableAt.fun_comp' (f := fun w : ℂ => w-2*realComplex a)
      (g := fun w : ℂ => intrinsicHol h w (v a)) z hs hp
  have hFixed : DifferentiableAt ℂ (anchoredGap h u v a) z :=
    DifferentiableAt.fun_comp' (f := fun w : ℂ => intrinsicHol h (w-2*realComplex a) (v a))
      (g := fun u' => inner ℂ (u a) u') z (innerSL ℂ (u a)).differentiableAt hOrbit
  apply (hFixed.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hza] with w hw
  exact fullGap_eq_of_anchor h u v hu hv ha (lt_of_le_of_lt (by positivity : 0 ≤ 2*(a:ℝ)) hw) hw.le






theorem fullGap_real_exact {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (u v : ℝ≥0→Hilb h)
    (hU : ∀ a t : ℝ≥0,0<a → u (a+t)=intrinsicT_reflected h t (u a))
    (hV : ∀ a t : ℝ≥0,0<a → v (a+t)=intrinsicT_reflected h t (v a))
    {a : ℝ≥0} (ha : 0<a) :
    fullGap h u v ((2*(a:ℝ):ℝ):ℂ)=inner ℂ (u a) (v a) := by
  have he : ((2*(a:ℝ):ℝ):ℂ) = 2*realComplex a := by simp [realComplex,Complex.ofReal_mul]
  have hz : 0<(((2*(a:ℝ):ℝ):ℂ)).re := by
    rw [Complex.ofReal_re]
    exact mul_pos zero_lt_two ha
  rw [fullGap_eq_of_anchor h u v hU hV ha hz (by rw [Complex.ofReal_re])]
  unfold anchoredGap
  rw [he,sub_self,show (0:ℂ)=realComplex 0 by rfl,intrinsicHol_real,intrinsicT_zero_reflected] <;> rfl



theorem fullGap_bound (h : ReflectedOSTimeData F) (u v : ℝ≥0→Hilb h)
    (hU : ∀ a t : ℝ≥0,0<a → u (a+t)=intrinsicT_reflected h t (u a))
    (hV : ∀ a t : ℝ≥0,0<a → v (a+t)=intrinsicT_reflected h t (v a))
    {a : ℝ≥0} (ha : 0<a) {z : ℂ} (hz : 0<z.re) (hza : 2*(a:ℝ)≤z.re) :
    ‖fullGap h u v z‖≤‖u a‖*‖v a‖ := by
  rw [fullGap_eq_of_anchor h u v hU hV ha hz hza,anchoredGap]
  have hShift : z-2*realComplex a∈closedHalf := by
    change 0≤(z-2*realComplex a).re
    simpa [realComplex] using (sub_nonneg.mpr hza)
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((intrinsicHol h (z-2*realComplex a)).le_opNorm (v a)).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) ((intrinsicHol_semigroup h).1 _ hShift)

theorem fullGap_continuousOn_parametric (h : ReflectedOSTimeData F)
    {P : Type*} [TopologicalSpace P] (S : Set P) (hS : IsOpen S) (U V : ℝ≥0→P→Hilb h)
    (hU : ∀ a,0<a → ContinuousOn (U a) S) (hV : ∀ a,0<a → ContinuousOn (V a) S)
    (hU' : ∀ p∈S,∀ a s,0<a → U (a+s) p=intrinsicT_reflected h s (U a p))
    (hV' : ∀ p∈S,∀ a s,0<a → V (a+s) p=intrinsicT_reflected h s (V a p))
    (c : P→ℂ) (hC : Continuous c) (hc : ∀ p∈S,0<(c p).re) :
    ContinuousOn (fun w : P => fullGap h (fun a => U a w) (fun a => V a w) (c w)) S := by
  intro w hw
  let a := chosenAnchor (c w)
  have ha := chosenAnchor_pos (hc w hw)
  have hwa := chosenAnchor_valid (hc w hw)
  let Q (p : P) := c p-2*realComplex a
  have hcQ : Continuous Q := hC.sub continuous_const
  have hQa : Q w∈openHalf := by
    change 0<(c w-2*realComplex a).re
    simpa [realComplex] using sub_pos.mpr hwa
  have hOp := (((intrinsicHol_semigroup h).2.2.2.1 _ hQa).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hQa)).continuousAt.comp hcQ.continuousAt
  have hUA : ContinuousAt (U a) w := (hU a ha w hw).continuousAt (hS.mem_nhds hw)
  have hVA : ContinuousAt (V a) w := (hV a ha w hw).continuousAt (hS.mem_nhds hw)
  have hf : ContinuousAt (fun p : P => inner ℂ (U a p) (intrinsicHol h (Q p) (V a p))) w :=
    hUA.inner (hOp.clm_apply hVA)
  apply (hf.congr ?_).continuousWithinAt
  filter_upwards [hS.mem_nhds hw,
    (isOpen_lt continuous_const (Complex.continuous_re.comp hC)).mem_nhds hwa] with p hps hp
  exact (fullGap_eq_of_anchor h (fun b => U b p) (fun b => V b p) (hU' p hps) (hV' p hps) ha
    (hc p hps) hp.le).symm

theorem fullGap_joint_continuous (h : ReflectedOSTimeData F)
    {P : Type*} [TopologicalSpace P] (S : Set P) (hS : IsOpen S) (U V : ℝ≥0→P→Hilb h)
    (hU : ∀ a,0<a → ContinuousOn (U a) S) (hV : ∀ a,0<a → ContinuousOn (V a) S)
    (hU' : ∀ p∈S,∀ a s,0<a → U (a+s) p=intrinsicT_reflected h s (U a p))
    (hV' : ∀ p∈S,∀ a s,0<a → V (a+s) p=intrinsicT_reflected h s (V a p)) :
    ContinuousOn (fun (w : P × ℂ) => fullGap h (fun a => U a w.1) (fun a => V a w.1) w.2)
      (S ×ˢ openHalf) :=
  fullGap_continuousOn_parametric h (S×ˢopenHalf)
    (hS.prod (isOpen_lt continuous_const Complex.continuous_re))
    (fun a p => U a p.1) (fun a p => V a p.1)
    (fun a ha => (hU a ha).comp continuous_fst.continuousOn (fun _ hz => hz.1))
    (fun a ha => (hV a ha).comp continuous_fst.continuousOn (fun _ hz => hz.1))
    (fun p hp => hU' p.1 hp.1) (fun p hp => hV' p.1 hp.1)
    Prod.snd continuous_snd (fun _ hp => hp.2)

/-- A genuine cut: the indicated single middle gap separates a
left packet with reversed slots from a right packet in forward order. -/
structure TimeCut (k : ℕ) where
  left : ℕ
  right : ℕ
  arity : left+(right+1)=k

def TimeCut.ofIndex {k} (i : Fin k) : TimeCut k :=
  ⟨i.val,k-(i.val+1),by omega⟩

def independentCutTime {m n : ℕ} (l : Fin m→ℂ) (c : ℂ) (r : Fin n→ℂ) :
    Fin (m+(n+1))→ℂ :=
  Fin.append (fun i => star (l i.rev)) (Fin.cons c r)

def independentCutSpace {m n : ℕ} (l : Fin m→SpatialGap) (c : SpatialGap) (r : Fin n→SpatialGap) :
    Fin (m+(n+1))→SpatialGap :=
  Fin.append (fun i => -l i.rev) (Fin.cons c r)

private theorem independentCutSpace_bound {m n : ℕ} {R : ℝ} (hR : 0≤R)
    {l : Fin m→SpatialGap} {c : SpatialGap} {r : Fin n→SpatialGap}
    (hl : ‖l‖≤R) (hc : ‖c‖≤R) (hr : ‖r‖≤R) : ‖independentCutSpace l c r‖≤R := by
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [independentCutSpace,Fin.append_left,norm_neg] using
      (norm_le_pi_norm l j.rev).trans hl
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [independentCutSpace,Fin.append_right,Fin.cons_zero] using hc
    · simpa only [independentCutSpace,Fin.append_right,Fin.cons_succ] using
        (norm_le_pi_norm r j).trans hr

theorem reflected_cut_spatial_diagonal_norms {m n : ℕ}
    (l : Fin m→SpatialGap) (c : SpatialGap) (r : Fin n→SpatialGap) :
    ‖independentCutSpace l 0 l‖≤‖independentCutSpace l c r‖ ∧
    ‖independentCutSpace r 0 r‖≤‖independentCutSpace l c r‖ := by
  let x := independentCutSpace l c r
  have hL : ‖l‖≤‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
    intro j
    simpa only [x,independentCutSpace,Fin.append_left,norm_neg,Fin.rev_rev] using
      norm_le_pi_norm x (Fin.castAdd (n+1) j.rev)
  have hR : ‖r‖≤‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
    intro j
    simpa only [x,independentCutSpace,Fin.append_right,Fin.cons_succ] using
      norm_le_pi_norm x (Fin.natAdd m j.succ)
  constructor
  · exact independentCutSpace_bound (norm_nonneg x) hL (by simpa using norm_nonneg x) hL
  · exact independentCutSpace_bound (norm_nonneg x) hR (by simpa using norm_nonneg x) hR
/-- The literal spatial projections paired with the physical time
cut. Only the left relative spatial increments reverse and negate;
the middle is the difference of the two first spatial anchors. -/
def TimeCut.leftSpace {k : ℕ} (s : TimeCut k) (x : Fin k→SpatialGap) : Fin s.left→SpatialGap :=
  fun i => -x (Fin.cast s.arity (Fin.castAdd (s.right+1) i.rev))
def TimeCut.middleSpace {k : ℕ} (s : TimeCut k) (x : Fin k→SpatialGap) : SpatialGap :=
  x (Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1))))
def TimeCut.rightSpace {k : ℕ} (s : TimeCut k) (x : Fin k→SpatialGap) : Fin s.right→SpatialGap :=
  fun i => x (Fin.cast s.arity (Fin.natAdd s.left i.succ))
theorem physical_space_cut_assemble {m n : ℕ} (x : Fin (m+(n+1))→SpatialGap) :
    let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
    independentCutSpace (j.leftSpace x) (j.middleSpace x) (j.rightSpace x)=x := by
  refine funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [independentCutSpace,Fin.append_left,TimeCut.leftSpace,Fin.rev_rev,Fin.cast_eq_self,neg_neg]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp only [independentCutSpace,Fin.append_right,Fin.cons_zero,TimeCut.middleSpace,Fin.cast_eq_self]
    · simp only [independentCutSpace,Fin.append_right,Fin.cons_succ,TimeCut.rightSpace,Fin.cast_eq_self]
def axisMiddle {k : ℕ} (j : TimeCut k) : Fin k :=
  Fin.cast j.arity (Fin.natAdd j.left (0 : Fin (j.right+1)))

def axisLeft {k : ℕ} (j : TimeCut k) (p : Fin k→ℝ) (i : Fin j.left) : ℝ :=
  p (Fin.cast j.arity (Fin.castAdd (j.right+1) i.rev))

def axisRight {k : ℕ} (j : TimeCut k) (p : Fin k→ℝ) (i : Fin j.right) : ℝ :=
  p (Fin.cast j.arity (Fin.natAdd j.left i.succ))

private theorem axisMiddle_index {k : ℕ} (i : Fin k) : axisMiddle (TimeCut.ofIndex i) = i := by
  apply Fin.ext
  change i.val+0=i.val
  simp

private theorem axisLeft_off_middle {k : ℕ} (j : TimeCut k) (i : Fin j.left) :
    Fin.cast j.arity (Fin.castAdd (j.right+1) i.rev) ≠ axisMiddle j := by
  intro h
  have q := congrArg Fin.val h
  change i.rev.val=j.left+0 at q
  exact (Nat.ne_of_lt i.rev.isLt) (by simpa using q)

private theorem axisRight_off_middle {k : ℕ} (j : TimeCut k) (i : Fin j.right) :
    Fin.cast j.arity (Fin.natAdd j.left i.succ) ≠ axisMiddle j := by
  intro h
  have q := congrArg Fin.val h
  change j.left+(i.val+1)=j.left+0 at q
  omega

def centerAxisTime {k : ℕ} (j : TimeCut k) (p : Fin k→ℝ) (c : ℂ) : Fin k→ℂ :=
  Function.update (realVectorCutoff p) (axisMiddle j) c

private theorem centerAxisTime_assemble {m n : ℕ} (p : Fin (m+(n+1))→ℝ) (c : ℂ) :
    let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
    independentCutTime (realVectorCutoff (axisLeft j p)) c (realVectorCutoff (axisRight j p))=centerAxisTime j p c := by
  classical
  let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have hn : Fin.castAdd (n+1) a≠axisMiddle j := by simpa [j] using axisLeft_off_middle j a.rev
    simp only [independentCutTime,Fin.append_left,realVectorCutoff,Complex.conj_ofReal,centerAxisTime,
      Function.update_of_ne hn,axisLeft,Fin.rev_rev,Fin.cast_eq_self,j]
    exact Complex.conj_ofReal _
  · refine Fin.cases ?_ (fun b => ?_) b
    · simp [independentCutTime,centerAxisTime,axisMiddle,j]
    · have hn : Fin.natAdd m b.succ≠axisMiddle j := axisRight_off_middle j b
      simp only [independentCutTime,Fin.append_right,Fin.cons_succ,realVectorCutoff,centerAxisTime,
        Function.update_of_ne hn,axisRight,Fin.cast_eq_self,j]

private theorem exp_re_pos_on_axis {w : ℂ} (hw : |w.im|<Real.pi/2) : 0<(Complex.exp w).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw))

theorem nativeAxisRaw_real {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (u : (m : ℕ)→ℝ≥0→(SpatialGap×(Fin m→SpatialGap))→(Fin m→ℝ)→Hilb h)
    (hAdvance : ∀ m (a s : ℝ≥0),0<a → ∀ p t,(∀ i,0<t i) → u m (a+s) p t=intrinsicT_reflected h s (u m a p t))
    (hG : ∀ m n (a : ℝ≥0),0<a → ∀ p q (t : Fin m→ℝ) (v : Fin n→ℝ),
      (∀ i,0<t i) → (∀ i,0<v i) →
      inner ℂ (u m a p t) (u n a q v) = R (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
          (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v)))
    {k : ℕ} (j : TimeCut k) (p : Fin k→SpatialGap) (t : Fin k→ℝ) (ht : ∀ i,0<t i) :
    fullGap h (fun a => u j.left a (0,j.leftSpace p) (axisLeft j t))
      (fun a => u j.right a (j.middleSpace p,j.rightSpace p) (axisRight j t)) (t (axisMiddle j):ℂ)
      =R k p t := by
  rcases j with ⟨m,n,hk⟩
  subst k
  let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
  let l := axisLeft j t
  let r := axisRight j t
  let a : ℝ≥0 := ⟨t (axisMiddle j)/2,(div_pos (ht _) (by norm_num)).le⟩
  have ha : 0<a := by exact div_pos (ht _) (by norm_num)
  have he : 2*(a:ℝ)=t (axisMiddle j) := by change 2*(t (axisMiddle j)/2)=_; ring
  have hl : ∀ i,0<l i := fun _ => ht _
  have hr : ∀ i,0<r i := fun _ => ht _
  have htEq : Fin.append (fun i : Fin m => l i.rev) (Fin.cons (2*(a:ℝ)) r)=t := by
    funext q
    refine Fin.addCases (fun i => ?_) (fun i => ?_) q
    · simp only [Fin.append_left,l,axisLeft,Fin.rev_rev,Fin.cast_eq_self,j]
    · refine Fin.cases ?_ (fun x => ?_) i
      · simp only [Fin.append_right,Fin.cons_zero,he,axisMiddle,Fin.cast_eq_self,j]
      · simp only [Fin.append_right,Fin.cons_succ,r,axisRight,Fin.cast_eq_self,j]
  change fullGap h (fun a => u m a (0,j.leftSpace p) l)
    (fun a => u n a (j.middleSpace p,j.rightSpace p) r) (t (axisMiddle j):ℂ)=_
  rw [←he,fullGap_real_exact h _ _
    (fun a s ha => hAdvance m a s ha _ _ hl)
    (fun a s ha => hAdvance n a s ha _ _ hr) ha,hG m n a ha _ _ l r hl hr]
  rw [htEq,sub_zero,physical_space_cut_assemble p]
@[simp] private theorem stage_star_re (z : ℂ) : (star z).re=z.re := Complex.conj_re z

private theorem sumComplex_re {m : ℕ} (z : Fin m→ℂ) :
    (∑ i,z i).re=∑ i,(z i).re := map_sum Complex.reCLM _ _


theorem independentCutTime_shift {m n : ℕ} (e : ℝ) (l : Fin m→ℂ) (c : ℂ) (r : Fin n→ℂ) :
    independentCutTime (addCommonRealGap e l) (c+(e:ℂ)) (addCommonRealGap e r) =
      addCommonRealGap e (independentCutTime l c r) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [independentCutTime,Fin.append_left,addCommonRealGap,star_add,Complex.star_def,Complex.conj_ofReal]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [independentCutTime,Fin.append_right,Fin.cons_zero,addCommonRealGap]
    · simp only [independentCutTime,Fin.append_right,Fin.cons_succ,addCommonRealGap]

theorem independentCutTime_sumRe {m n : ℕ} (l : Fin m→ℂ) (c : ℂ) (r : Fin n→ℂ) :
    (∑ i,independentCutTime l c r i).re = (∑ i,(l i).re)+c.re+(∑ i,(r i).re) := by
  rw [show (∑ i,independentCutTime l c r i).re=∑ i,(independentCutTime l c r i).re from
    map_sum Complex.reCLM _ _,Fin.sum_univ_add]
  simp only [independentCutTime,Fin.append_left,Fin.append_right,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Complex.star_def,Complex.conj_re]
  rw [show (∑ i : Fin m,(l i.rev).re)=∑ i,(l i).re from Equiv.sum_comp Fin.revPerm (fun i : Fin m => (l i).re)]
  ring

/-- The exact initial reflected diagonal estimate from the unshifted real
OS data. The central half-gap may approach the imaginary axis; the
common positive cutoff gives both true diagonal states a positive real
gap without assuming any analytic continuation of their internal times. -/
theorem actual_first_axis_budget_from_real {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {m n : ℕ} {C : ℝ} (hC : 0≤C) (B M : ℕ)
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (old : ∀ d,0<d → ∀ x (t : Fin d→ℝ),(∀ i,0<t i) → ∀ e:ℝ,0<e →
      ‖R d x (fun i => t i+e)‖≤C^d*(d:ℝ)^(B*d)*
        (((1+∑ i,(t i+e))/(d:ℝ))*regulator d e*(1+‖x‖))^(M*d))
    (u : ℝ≥0→(Fin m→ℝ)→Hilb h) (v : ℝ≥0→(Fin n→ℝ)→Hilb h)
    (hU : ∀ t,(∀ i,0<t i) → ∀ a s : ℝ≥0,0<a → u (a+s) t=intrinsicT_reflected h s (u a t))
    (hV : ∀ t,(∀ i,0<t i) → ∀ a s : ℝ≥0,0<a → v (a+s) t=intrinsicT_reflected h s (v a t))
    (x : Fin m→SpatialGap) (cₓ : SpatialGap) (y : Fin n→SpatialGap)
    (hL : ∀ a : ℝ≥0,0<a → ∀ t : Fin m→ℝ,(∀ i,0<t i) →
      inner ℂ (u a t) (u a t) = R (m+(m+1)) (independentCutSpace x 0 x)
        (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) t)))
    (hR : ∀ a : ℝ≥0,0<a → ∀ t : Fin n→ℝ,(∀ i,0<t i) →
      inner ℂ (v a t) (v a t) = R (n+(n+1)) (independentCutSpace y 0 y)
        (Fin.append (fun i : Fin n => t i.rev) (Fin.cons (2*(a:ℝ)) t)))
    {e : ℝ} (he : 0<e) (l : Fin m→ℝ) (r : Fin n→ℝ) {c : ℂ} (hc : 0<c.re)
    (hl : ∀ i,0<l i) (hr : ∀ i,0<r i) :
    let k := m+(n+1)
    let Z := addCommonRealGap e (independentCutTime (realVectorCutoff l) c (realVectorCutoff r))
    ‖fullGap h (fun a => u a (fun i => l i+e)) (fun a => v a (fun i => r i+e)) (c+(e:ℂ))‖ ≤
      stageEnvelope C B k 1 *
        (‖(1+∑ i,Z i)/(k:ℂ)‖*regulator k e*(1+‖independentCutSpace x cₓ y‖))^(M*k) := by
  let p := m+(m+1)
  let q := n+(n+1)
  let k := m+(n+1)
  let Z := addCommonRealGap e (independentCutTime (realVectorCutoff l) c (realVectorCutoff r))
  let X := independentCutSpace x cₓ y
  let L (i : Fin m) := l i+e
  let V (i : Fin n) := r i+e
  let c' := c+(e:ℂ)
  have hc' : 0<c'.re := by simpa [c'] using add_pos hc he
  let a : ℝ≥0 := ⟨c'.re/2,by positivity⟩
  have ha : 0<a := by exact div_pos hc' (by norm_num)
  have haE : 2*(a:ℝ)=c'.re := by change 2*(c'.re/2)=_; ring
  have hLp : ∀ i,0<L i := fun i => add_pos (hl i) he
  have hVp : ∀ i,0<V i := fun i => add_pos (hr i) he
  have hp : 0<p := by dsimp [p]; omega
  have hq : 0<q := by dsimp [q]; omega
  have hpq : p+q=2*k := by dsimp [p,q,k]; omega
  let tl : Fin p→ℝ := Fin.append (fun i : Fin m => l i.rev) (Fin.cons c.re l)
  let tr : Fin q→ℝ := Fin.append (fun i : Fin n => r i.rev) (Fin.cons c.re r)
  have htl : ∀ i,0<tl i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [tl] using hl j.rev
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [tl] using hc
      · simpa [tl] using hl j
  have htr : ∀ i,0<tr i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [tr] using hr j.rev
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [tr] using hc
      · simpa [tr] using hr j
  have hcE : c.re+e=c'.re := by simp [c']
  have htlE : Fin.append (fun i : Fin m => L i.rev) (Fin.cons (2*(a:ℝ)) L) = fun i => tl i+e := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [L,tl]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [tl,haE,←hcE]
      · simp [L,tl]
  have htrE : Fin.append (fun i : Fin n => V i.rev) (Fin.cons (2*(a:ℝ)) V) = fun i => tr i+e := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [V,tr]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [tr,haE,←hcE]
      · simp [V,tr]
  let P : ℝ := 1+∑ i, (tl i+e)
  let Q : ℝ := 1+∑ i, (tr i+e)
  have hP : 0≤P := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (add_pos (htl i) he).le)
  have hQ : 0≤Q := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (add_pos (htr i) he).le)
  have hRevL : (∑ i : Fin m,L i.rev)=∑ i,L i :=
    Equiv.sum_comp (Fin.revPerm : Fin m≃Fin m) (fun i => L i)
  have hRevR : (∑ i : Fin n,V i.rev)=∑ i,V i :=
    Equiv.sum_comp (Fin.revPerm : Fin n≃Fin n) (fun i => V i)
  have hsumL : ∑ i, (tl i+e) = 2*(∑ i,L i)+c'.re := by
    rw [← htlE,Fin.sum_univ_add,Fin.sum_univ_succ]
    simp only [Fin.append_left,Fin.append_right,Fin.cons_zero,Fin.cons_succ,haE]
    rw [hRevL]
    ring
  have hsumR : ∑ i, (tr i+e) = 2*(∑ i,V i)+c'.re := by
    rw [← htrE,Fin.sum_univ_add,Fin.sum_univ_succ]
    simp only [Fin.append_left,Fin.append_right,Fin.cons_zero,Fin.cons_succ,haE]
    rw [hRevR]
    ring
  have hZ : ∑ i, (Z i).re = (∑ i,L i)+c'.re+∑ i,V i := by
    rw [←sumComplex_re]
    change (∑ i,addCommonRealGap e (independentCutTime (realVectorCutoff l) c (realVectorCutoff r)) i).re=_
    rw [←independentCutTime_shift,independentCutTime_sumRe]
    rfl
  have hS : P+Q=2*(1+∑ i,Z i:ℂ).re := by
    unfold P Q
    rw [Complex.add_re,Complex.one_re,sumComplex_re,hZ,hsumL,hsumR]
    ring
  obtain ⟨hsp,hsq⟩ := reflected_cut_spatial_diagonal_norms x cₓ y
  have h₁ : ‖u a L‖^2 ≤ stageEnvelope C B p 0*
      (P/(p:ℝ)*regulator p e*(1+‖X‖))^(p*M) := by
    have hh := old p hp (independentCutSpace x 0 x) tl htl e he
    have hSame := congrArg norm (hL a ha L hLp)
    rw [htlE,inner_self_eq_norm_sq_to_K (𝕜:=ℂ),norm_pow] at hSame
    change ‖((‖u a L‖:ℝ):ℂ)‖^2 = _ at hSame
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hSame
    rw [hSame,Nat.mul_comm p M]
    refine hh.trans ?_
    unfold stageEnvelope
    simp only [Nat.mul_zero,pow_zero,mul_one]
    have hReg : 0≤regulator p e := by unfold regulator; positivity
    change C^p*(p:ℝ)^(B*p)*(P/(p:ℝ)*regulator p e*(1+‖independentCutSpace x 0 x‖))^(M*p) ≤ _
    gcongr
  have h₂ : ‖v a V‖^2 ≤ stageEnvelope C B q 0*
      (Q/(q:ℝ)*regulator q e*(1+‖X‖))^(q*M) := by
    have hh := old q hq (independentCutSpace y 0 y) tr htr e he
    have hSame := congrArg norm (hR a ha V hVp)
    rw [htrE,inner_self_eq_norm_sq_to_K (𝕜:=ℂ),norm_pow] at hSame
    change ‖((‖v a V‖:ℝ):ℂ)‖^2 = _ at hSame
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hSame
    rw [hSame,Nat.mul_comm q M]
    refine hh.trans ?_
    unfold stageEnvelope
    simp only [Nat.mul_zero,pow_zero,mul_one]
    have hReg : 0≤regulator q e := by unfold regulator; positivity
    change C^q*(q:ℝ)^(B*q)*(Q/(q:ℝ)*regulator q e*(1+‖independentCutSpace y 0 y‖))^(M*q) ≤ _
    gcongr
  have hh := fullGap_bound h (fun a => u a L) (fun a => v a V)
    (hU L hLp) (hV V hVp) ha hc' haE.le
  change ‖fullGap h (fun a => u a L) (fun a => v a V) c'‖ ≤
    stageEnvelope C B k 1 * (‖(1+∑ i,Z i)/(k:ℂ)‖*regulator k e*(1+‖X‖))^(M*k)
  rw [Nat.mul_comm M k]
  exact reflected_cut_stage _ (u a L) (v a V) hh hp hq hpq hC hP hQ he
    (by positivity : 0≤1+‖X‖) B 0 M (1+∑ i,Z i) hS h₁ h₂


private theorem centerAxisTime_continuous {k : ℕ} (j : TimeCut k) :
    Continuous (fun (w : (Fin k→ℝ) × ℂ) => centerAxisTime j w.1 w.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i=axisMiddle j
  · subst i
    simpa only [centerAxisTime,Function.update_self] using
      (continuous_snd : Continuous (Prod.snd : (Fin k→ℝ) × ℂ → ℂ))
  · simpa only [centerAxisTime,Function.update_of_ne hi,realVectorCutoff,Function.comp_def] using
      Complex.continuous_ofReal.comp ((continuous_apply i).comp
        (continuous_fst : Continuous (Prod.fst : (Fin k→ℝ) × ℂ → (Fin k→ℝ))))

/-- Each genuine center ray lies in the first angular domain: its
unique non-real gap contributes the entire angle sum. -/
theorem centerAxisTime_mem_firstAngularDomain {k : ℕ} (j : TimeCut k)
    (t : Fin k→ℝ) (ht : ∀ i,0<t i) {c : ℂ} (hc : 0<c.re) :
    centerAxisTime j t c∈firstAngularDomain k := by
  classical
  refine ⟨fun i => ?_,?_⟩
  · change 0<(centerAxisTime j t c i).re
    by_cases hi : i=axisMiddle j
    · subst i; simpa only [centerAxisTime,Function.update_self] using hc
    · simpa only [centerAxisTime,Function.update_of_ne hi,realVectorCutoff,Complex.ofReal_re] using ht i
  · change ∑ i, |(centerAxisTime j t c i).arg| < Real.pi/2
    rw [Finset.sum_eq_single (axisMiddle j)]
    · rw [centerAxisTime,Function.update_self]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hc)
    · intro i _ hi
      simp only [centerAxisTime,Function.update_of_ne hi,realVectorCutoff,
        Complex.arg_ofReal_of_nonneg (ht i).le,abs_zero]
    · simp

/-- The holomorphic first angular representative recovers the genuine
native sharp-packet coefficient on every single complex center ray,
without assuming agreement of different regulators or continuation
paths. The proof applies the real-trace identity along the one
varying physical coordinate. -/
theorem actual_first_axis_trace {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (u : (m : ℕ)→ℝ≥0→(SpatialGap×(Fin m→SpatialGap))→(Fin m→ℝ)→Hilb h)
    (hAdvance : ∀ m (a s : ℝ≥0),0<a → ∀ p t,(∀ i,0<t i) →
      u m (a+s) p t=intrinsicT_reflected h s (u m a p t))
    (hG : ∀ m n (a : ℝ≥0),0<a → ∀ p q (t : Fin m→ℝ) (v : Fin n→ℝ),
      (∀ i,0<t i) → (∀ i,0<v i) →
      inner ℂ (u m a p t) (u n a q v) = R (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
          (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v)))
    {k : ℕ} (J : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ)
    (hJa : ∀ x, AnalyticOnNhd ℂ (J x) (firstAngularDomain k))
    (hJr : ∀ x t,(∀ i,0<t i) → J x (realVectorCutoff t)=R k x t)
    (j : TimeCut k) (p : Fin k→SpatialGap) (t : Fin k→ℝ) (ht : ∀ i,0<t i)
    {c : ℂ} (hc : 0<c.re) :
    J p (centerAxisTime j t c) =
      fullGap h (fun a => u j.left a (0,j.leftSpace p) (axisLeft j t))
        (fun a => u j.right a (j.middleSpace p,j.rightSpace p) (axisRight j t)) c := by
  classical
  let U (a : ℝ≥0) := u j.left a (0,j.leftSpace p) (axisLeft j t)
  let V (a : ℝ≥0) := u j.right a (j.middleSpace p,j.rightSpace p) (axisRight j t)
  have hU (a s : ℝ≥0) (ha : 0<a) := hAdvance j.left a s ha (0,j.leftSpace p)
    (axisLeft j t) (fun i => ht _)
  have hV (a s : ℝ≥0) (ha : 0<a) := hAdvance j.right a s ha (j.middleSpace p,j.rightSpace p)
    (axisRight j t) (fun i => ht _)
  let f (z : ℂ) := J p (centerAxisTime j t z)
  let g := fullGap h U V
  have hCenter : Differentiable ℂ (centerAxisTime j t) := by
    intro z
    apply differentiableAt_pi.2
    intro i
    by_cases hi : i=axisMiddle j
    · subst i
      simp only [centerAxisTime,Function.update_self]
      exact differentiableAt_id
    · simpa only [centerAxisTime,Function.update_of_ne hi] using
        (differentiableAt_const (c := realVectorCutoff t i) : DifferentiableAt ℂ (fun _ : ℂ => realVectorCutoff t i) z)
  have hf : DifferentiableOn ℂ f openHalf :=
    (hJa p).differentiableOn.comp hCenter.differentiableOn
      (fun z hz => centerAxisTime_mem_firstAngularDomain j t ht hz)
  have hg : DifferentiableOn ℂ g openHalf := fullGap_holomorphic h U V hU hV
  have hReal (r : ℝ) (hr : 0<r) : f (r:ℂ)=g (r:ℂ) := by
    let t' := Function.update t (axisMiddle j) r
    have ht' (i : Fin k) : 0<t' i := by
      by_cases hi : i=axisMiddle j
      · subst i; simpa [t'] using hr
      · simpa [t',Function.update_of_ne hi] using ht i
    have hT : realVectorCutoff t'=centerAxisTime j t (r:ℂ) := by
      funext i
      by_cases hi : i=axisMiddle j
      · subst i; simp [t',centerAxisTime,realVectorCutoff]
      · simp [t',centerAxisTime,realVectorCutoff,Function.update_of_ne hi]
    have hL : axisLeft j t'=axisLeft j t := by
      funext i
      simp [axisLeft,t',Function.update_of_ne (axisLeft_off_middle j i)]
    have hR : axisRight j t'=axisRight j t := by
      funext i
      simp [axisRight,t',Function.update_of_ne (axisRight_off_middle j i)]
    have h := nativeAxisRaw_real h R u hAdvance hG j p t' ht'
    rw [hL,hR,show t' (axisMiddle j)=r by simp [t']] at h
    change J p (centerAxisTime j t (r:ℂ)) = _
    rw [←hT,hJr p t' ht']
    exact h.symm
  let D : Set (Fin 1→ℂ) := {z | 0<(z 0).re}
  have hD : IsOpen D := isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0))
  let L : (Fin 1→ℂ)→L[ℂ]ℂ := ContinuousLinearMap.proj 0
  have hL : MapsTo L D openHalf := fun _ hz => hz
  have eq := eq_of_real_along_physical_vertical hD (hf.comp L.differentiable.differentiableOn hL)
    (hg.comp L.differentiable.differentiableOn hL)
    (fun x hx => hReal (x 0) hx)
    (z := fun _ => c)
    (fun a _ => by simpa [D,physicalVertical,rayCutoff,realVectorCutoff,Complex.mul_re] using hc)
  exact eq

set_option maxHeartbeats 600000 in
/-- Close the first positive angular stage from the original sharp
real states and their real estimate, using only one complex physical
gap on each axis and the genuine common translation operator. -/
theorem actual_OS_first_stage_from_real {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {C : ℝ} (hC : 0≤C) (B M : ℕ)
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (hR : ∀ k t,(∀ i,0<t i) → Continuous (fun x => R k x t))
    (old : ∀ d,0<d → ∀ x (t : Fin d→ℝ),(∀ i,0<t i) → ∀ e:ℝ,0<e →
      ‖R d x (fun i => t i+e)‖≤C^d*(d:ℝ)^(B*d)*
        (((1+∑ i,(t i+e))/(d:ℝ))*regulator d e*(1+‖x‖))^(M*d))
    (u : (m : ℕ)→ℝ≥0→(SpatialGap×(Fin m→SpatialGap))→(Fin m→ℝ)→Hilb h)
    (hAdvance : ∀ m (a s : ℝ≥0),0<a → ∀ p t,(∀ i,0<t i) → u m (a+s) p t=intrinsicT_reflected h s (u m a p t))
    (hUC : ∀ m a,0<a → ContinuousOn
      (fun w : (SpatialGap×(Fin m→SpatialGap))×(Fin m→ℝ) => u m a w.1 w.2)
      ((univ : Set (SpatialGap×(Fin m→SpatialGap))) ×ˢ {t | ∀ i,0<t i}))
    (hG : ∀ m n (a : ℝ≥0),0<a → ∀ p q (t : Fin m→ℝ) (v : Fin n→ℝ),
      (∀ i,0<t i) → (∀ i,0<v i) →
      inner ℂ (u m a p t) (u n a q v) = R (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
          (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v)))
    {k : ℕ} (hk : 0<k) :
    ∃ J : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ,
      (∀ x,AnalyticOnNhd ℂ (J x) (firstAngularDomain k)) ∧
      ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => J w.1 w.2)
        ((univ : Set (Fin k→SpatialGap)) ×ˢ firstAngularDomain k) ∧
      (∀ x t,(∀ i,0<t i) → J x (realVectorCutoff t)=R k x t) ∧
      (∀ x (e : ℝ),0<e → ∀ z,z∈firstAngularDomain k →
        ‖J x (addCommonRealGap e z)‖≤stageEnvelope C B k 1*
          (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*regulator k e*(1+‖x‖))^(M*k)) ∧
      ∀ (j : TimeCut k) p t,(∀ i,0<t i) → ∀ c:ℂ,0<c.re →
        J p (centerAxisTime j t c) =
          fullGap h (fun a => u j.left a (0,j.leftSpace p) (axisLeft j t))
            (fun a => u j.right a (j.middleSpace p,j.rightSpace p) (axisRight j t)) c := by
  classical
  let s (p : Fin k→SpatialGap) := 1+‖p‖
  let C' := stageEnvelope C B k 1
  let U (e : ℝ) (j : TimeCut k) (p : Fin k→SpatialGap) (a : ℝ≥0) (t : Fin k→ℝ) :=
    u j.left a (0,j.leftSpace p) (axisLeft j (fun i => t i+e))
  let V (e : ℝ) (j : TimeCut k) (p : Fin k→SpatialGap) (a : ℝ≥0) (t : Fin k→ℝ) :=
    u j.right a (j.middleSpace p,j.rightSpace p) (axisRight j (fun i => t i+e))
  let Z (e : ℝ) (j : TimeCut k) (t : Fin k→ℝ) (c : ℂ) :=
    addCommonRealGap e (centerAxisTime j t c)
  let E (x : RealLog k) : Fin k→ℝ := fun i => Real.exp (x i)
  let Q (e : ℝ) (j : TimeCut k) (p : Fin k→SpatialGap) (t : Fin k→ℝ) (c : ℂ) :=
    fullGap h (fun a => U e j p a t) (fun a => V e j p a t) (c+(e:ℂ))
      /stageHolFactor M e (s p) (Z e j t c)
  let A (e : ℝ) (i : Fin k) (p : Fin k→SpatialGap) (x : RealLog k) (w : ℂ) :=
    Q e (TimeCut.ofIndex i) p (E x) (Complex.exp w)
  have hs (p : Fin k→SpatialGap) : 0<s p := by unfold s; positivity
  have hsc : Continuous s := continuous_const.add continuous_norm
  have hC' : 0≤C' := by dsimp [C',stageEnvelope]; positivity
  have hRe (e : ℝ) (he : 0<e) (j : TimeCut k) (t : Fin k→ℝ) (ht : ∀ i,0<t i)
      (c : ℂ) (hc : 0<c.re) : ∀ i,0<(Z e j t c i).re := by
    intro i
    unfold Z centerAxisTime addCommonRealGap
    by_cases hi : i=axisMiddle j
    · subst i; rw [Function.update_self,Complex.add_re,Complex.ofReal_re]; positivity
    · simp only [Function.update_of_ne hi,realVectorCutoff,Complex.add_re,Complex.ofReal_re]
      exact add_pos (ht i) he
  have hReal (e : ℝ) (he : 0<e) (i : Fin k) (p : Fin k→SpatialGap) (x : RealLog k) :
      A e i p x (x i:ℂ)=R k p (fun j => Real.exp (x j)+e) /
        stageHolFactor M e (s p) (realVectorCutoff (fun j => Real.exp (x j)+e)) := by
    let j := TimeCut.ofIndex i
    let t : Fin k→ℝ := fun i' => E x i'+e
    have ht (i' : Fin k) : 0<t i' := add_pos (Real.exp_pos _) he
    have hw : Complex.exp (x i:ℂ)=(E x i:ℂ) := by rw [←Complex.ofReal_exp]
    have hz : Z e j (E x) (E x i:ℂ)=realVectorCutoff t := by
      funext q
      by_cases hq : q=i
      · subst q; simp [Z,centerAxisTime,axisMiddle_index,j,addCommonRealGap,realVectorCutoff,t]
      · simp [Z,centerAxisTime,axisMiddle_index,j,addCommonRealGap,realVectorCutoff,t,hq]
    have hMiddle : ((E x i:ℝ):ℂ)+(e:ℂ)=(t (axisMiddle j):ℂ) := by
      simp [axisMiddle_index,j,t]
    change Q e j p (E x) (Complex.exp (x i:ℂ))=_
    rw [hw]
    unfold Q
    rw [hz,hMiddle]
    apply congrArg (fun z => z / stageHolFactor M e (s p) (realVectorCutoff t))
    exact nativeAxisRaw_real h R u hAdvance hG j p t ht
  have hIgnore (e : ℝ) (_he : 0<e) (i : Fin k) (p : Fin k→SpatialGap) (x y : RealLog k) (w : ℂ)
      (hxy : ∀ j : Fin k,j≠i → x j=y j) : A e i p x w=A e i p y w := by
    let j := TimeCut.ofIndex i
    have hmid : axisMiddle j=i := axisMiddle_index _
    have heq (q) (hq : q≠axisMiddle j) : E x q=E y q := by
      dsimp only [E]; exact congrArg Real.exp (hxy q (hmid ▸ hq))
    have hL : axisLeft j (fun i => E x i+e)=axisLeft j (fun i => E y i+e) := by
      funext a; exact congrArg (fun u : ℝ => u+e) (heq _ (axisLeft_off_middle j a))
    have hR' : axisRight j (fun i => E x i+e)=axisRight j (fun i => E y i+e) := by
      funext a; exact congrArg (fun u : ℝ => u+e) (heq _ (axisRight_off_middle j a))
    have hZ : Z e j (E x) (Complex.exp w)=Z e j (E y) (Complex.exp w) := by
      apply congrArg (addCommonRealGap e)
      funext a
      by_cases ha : a=axisMiddle j
      · subst a; simp [centerAxisTime]
      · simp [centerAxisTime,ha,realVectorCutoff,heq a ha]
    change Q e j p (E x) (Complex.exp w)=Q e j p (E y) (Complex.exp w)
    unfold Q U V
    rw [hZ,hL,hR']
  have hAnal (e : ℝ) (he : 0<e) (i : Fin k) (p : Fin k→SpatialGap) (x : RealLog k) :
      DifferentiableOn ℂ (A e i p x) {z | |z.im|<Real.pi/2} := by
    intro w hw
    let j := TimeCut.ofIndex i
    let W (z : ℂ) := Complex.exp z+(e:ℂ)
    have ht : ∀ q,0<E x q := fun _ => Real.exp_pos _
    have hu (a b : ℝ≥0) (ha : 0<a) : U e j p (a+b) (E x)=intrinsicT_reflected h b (U e j p a (E x)) :=
      hAdvance _ a b ha _ _ (fun q => add_pos (ht _) he)
    have hv (a b : ℝ≥0) (ha : 0<a) : V e j p (a+b) (E x)=intrinsicT_reflected h b (V e j p a (E x)) :=
      hAdvance _ a b ha _ _ (fun q => add_pos (ht _) he)
    have hw' : W w∈openHalf := by
      change 0<(Complex.exp w+(e:ℂ)).re
      simp only [Complex.add_re,Complex.ofReal_re]
      exact add_pos (exp_re_pos_on_axis hw) he
    have hW : DifferentiableAt ℂ W w := by dsimp [W]; fun_prop
    have hGa := (fullGap_holomorphic h (fun a => U e j p a (E x)) (fun a => V e j p a (E x)) hu hv).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw')
    have hRaw := DifferentiableAt.fun_comp' w hGa hW
    have hZ : DifferentiableAt ℂ (fun z => Z e j (E x) (Complex.exp z)) w := by
      apply differentiableAt_pi.2
      intro q
      by_cases hq : q=axisMiddle j
      · subst q
        simpa only [Z,addCommonRealGap,centerAxisTime,Function.update_self] using hW
      · simp only [Z,addCommonRealGap,centerAxisTime,Function.update_of_ne hq,realVectorCutoff]
        exact differentiableAt_const _
    have hFac := (stageHolFactor_analytic M e (s p) (Z e j (E x) (Complex.exp w))).differentiableAt.comp w hZ
    exact (hRaw.fun_div hFac (stageHolFactor_ne_zero hk M he (hs p) (hRe e he j (E x) ht _ (exp_re_pos_on_axis hw)))).differentiableWithinAt
  have hCont (e : ℝ) (he : 0<e) (i : Fin k) (p : Fin k→SpatialGap) (δ : ℝ) (hδ : |δ|<Real.pi/2) :
      Continuous (fun x : RealLog k => A e i p x ((x i:ℂ)+(δ:ℂ)*I)) := by
    let j := TimeCut.ofIndex i
    let Y (x : RealLog k) := Complex.exp ((x i:ℂ)+(δ:ℂ)*I)
    have hY : Continuous Y := by
      apply Complex.continuous_exp.comp
      exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i)).add continuous_const
    have hYpos (x : RealLog k) : 0<(Y x).re := by
      apply exp_re_pos_on_axis
      simpa using hδ
    have hE : Continuous E :=
      continuous_pi fun q => Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) q)
    have hUc (a : ℝ≥0) (ha : 0<a) : Continuous (fun x => U e j p a (E x)) := by
      let X (x : RealLog k) : (SpatialGap×(Fin j.left→SpatialGap))×(Fin j.left→ℝ) :=
        ((0,j.leftSpace p),axisLeft j (fun i => E x i+e))
      have hX : Continuous X := continuous_const.prodMk
        (continuous_pi fun q => ((continuous_apply _).comp hE).add continuous_const)
      exact continuousOn_univ.1 ((hUC j.left a ha).comp hX.continuousOn
        (show MapsTo X univ _ from fun x _ => ⟨mem_univ _,fun _ => add_pos (Real.exp_pos _) he⟩))
    have hVc (a : ℝ≥0) (ha : 0<a) : Continuous (fun x => V e j p a (E x)) := by
      let X (x : RealLog k) : (SpatialGap×(Fin j.right→SpatialGap))×(Fin j.right→ℝ) :=
        ((j.middleSpace p,j.rightSpace p),axisRight j (fun i => E x i+e))
      have hX : Continuous X := continuous_const.prodMk
        (continuous_pi fun q => ((continuous_apply _).comp hE).add continuous_const)
      exact continuousOn_univ.1 ((hUC j.right a ha).comp hX.continuousOn
        (show MapsTo X univ _ from fun x _ => ⟨mem_univ _,fun _ => add_pos (Real.exp_pos _) he⟩))
    have hc := fullGap_joint_continuous h univ isOpen_univ (fun a x => U e j p a (E x))
      (fun a x => V e j p a (E x)) (fun a ha => (hUc a ha).continuousOn)
      (fun a ha => (hVc a ha).continuousOn)
      (fun x _ a s ha => hAdvance _ a s ha _ _ (fun _ => add_pos (Real.exp_pos _) he))
      (fun x _ a s ha => hAdvance _ a s ha _ _ (fun _ => add_pos (Real.exp_pos _) he))
    have hQ := continuousOn_univ.1 (hc.comp (continuous_id.prodMk (hY.add continuous_const)).continuousOn
      (show MapsTo (fun x : RealLog k => (x,Y x+(e:ℂ))) univ _ from
        fun x _ => ⟨mem_univ _,by change 0<(Y x+(e:ℂ)).re; rw [Complex.add_re,Complex.ofReal_re]; exact add_pos (hYpos x) he⟩))
    have hZ : Continuous (fun x => Z e j (E x) (Y x)) :=
      (addCommonRealGap_continuous e).comp ((centerAxisTime_continuous j).comp (hE.prodMk hY))
    let L (x : RealLog k) : (Fin k→SpatialGap)×(Fin k→ℂ) := (p,Z e j (E x) (Y x))
    have hL : Continuous L := continuous_const.prodMk hZ
    have hFac := (stageHolFactor_joint_continuous (k:=k) M e hsc).comp hL
    exact hQ.div hFac (fun x => stageHolFactor_ne_zero hk M he (hs p)
      (hRe e he j (E x) (fun _ => Real.exp_pos _) _ (hYpos x)))
  have hNorm (e : ℝ) (he : 0<e) (j : TimeCut k) (p : Fin k→SpatialGap) (t : Fin k→ℝ)
      (ht : ∀ i,0<t i) (c : ℂ) (hc : 0<c.re) : ‖Q e j p t c‖≤C' := by
    have hDen := stageHolFactor_ne_zero hk M he (hs p) (hRe e he j t ht c hc)
    rcases j with ⟨m,n,hk'⟩
    subst k
    let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
    let l := axisLeft j t
    let r := axisRight j t
    let a (b : ℝ≥0) (x : Fin m→ℝ) := u m b (0,j.leftSpace p) x
    let b (b : ℝ≥0) (y : Fin n→ℝ) := u n b (j.middleSpace p,j.rightSpace p) y
    have hl : ∀ i,0<l i := fun _ => ht _
    have hr : ∀ i,0<r i := fun _ => ht _
    have hL (q : ℝ≥0) (hq : 0<q) (x : Fin m→ℝ) (hx : ∀ i,0<x i) :
        inner ℂ (a q x) (a q x)=R (m+(m+1)) (independentCutSpace (j.leftSpace p) 0 (j.leftSpace p))
          (Fin.append (fun i : Fin m => x i.rev) (Fin.cons (2*(q:ℝ)) x)) := by
      simpa only [a,sub_self] using hG m m q hq (0,j.leftSpace p) (0,j.leftSpace p) x x hx hx
    have hR' (q : ℝ≥0) (hq : 0<q) (y : Fin n→ℝ) (hy : ∀ i,0<y i) :
        inner ℂ (b q y) (b q y)=R (n+(n+1)) (independentCutSpace (j.rightSpace p) 0 (j.rightSpace p))
          (Fin.append (fun i : Fin n => y i.rev) (Fin.cons (2*(q:ℝ)) y)) := by
      simpa only [b,sub_self] using hG n n q hq (j.middleSpace p,j.rightSpace p) (j.middleSpace p,j.rightSpace p) y y hy hy
    have hraw := actual_first_axis_budget_from_real h hC B M R old a b
      (fun t ht a s ha => hAdvance m a s ha _ t ht) (fun t ht a s ha => hAdvance n a s ha _ t ht)
      (j.leftSpace p) (j.middleSpace p) (j.rightSpace p) hL hR' he l r hc hl hr
    dsimp only at hraw
    rw [centerAxisTime_assemble t c,physical_space_cut_assemble p] at hraw
    change ‖Q e j p t c‖≤_
    unfold Q
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hDen)).2
    rw [norm_stageHolFactor M he (hs p).le]
    change ‖fullGap h (fun a' => a a' (fun i => l i+e)) (fun b' => b b' (fun i => r i+e)) (c+(e:ℂ))‖ ≤
      C'*(‖(1+∑ i,Z e j t c i)/((m+(n+1):ℕ):ℂ)‖*regulator (m+(n+1)) e*s p)^(M*(m+(n+1)))
    exact hraw
  have hSeed (e : ℝ) (he : 0<e) (x : RealLog k) :
      Continuous (fun p => R k p (fun j => Real.exp (x j)+e) /
        stageHolFactor M e (s p) (realVectorCutoff (fun j => Real.exp (x j)+e))) := by
    have ht (q : Fin k) : 0<Real.exp (x q)+e := add_pos (Real.exp_pos _) he
    let t : Fin k→ℝ := fun q => Real.exp (x q)+e
    let d : ℂ := (1+∑ i,realVectorCutoff t i)/(k:ℂ)
    have hPos : ∀ q,0<(realVectorCutoff t q).re := ht
    have hZ : Continuous (fun p => (((k:ℝ)⁻¹+e⁻¹)*s p : ℝ)) := continuous_const.mul hsc
    have hFac : Continuous (fun p => stageHolFactor M e (s p) (realVectorCutoff t)) :=
      ((continuous_const : Continuous (fun _ : Fin k→SpatialGap => d)).mul
        (Complex.continuous_ofReal.comp hZ)).pow (M*k)
    exact (hR k t ht).div hFac (fun p => stageHolFactor_ne_zero hk M he (hs p) hPos)
  obtain ⟨J,hJa,hJc,hJr,hJb⟩ :=
    first_OS_stage_from_normalized_axes hk M s hsc hs (R k) A hC' hReal hIgnore hAnal hCont hSeed
      (fun e he i p x w hw => hNorm e he (TimeCut.ofIndex i) p (E x)
        (fun _ => Real.exp_pos _) _ (exp_re_pos_on_axis hw))
  have hRealTrace p t (ht : ∀ i,0<t i) := hJr p t (realVectorCutoff_firstAngularDomain t ht)
  refine ⟨J,hJa,hJc,hRealTrace,?_,?_⟩
  · intro p e he z hz
    simpa only [C',s,regulator,mul_assoc] using hJb e he p z hz
  · intro j p t ht c hc
    exact actual_first_axis_trace h R u hAdvance hG J hJa hRealTrace j p t ht hc



/-- Complete first-angular-stage properties at one positive arity, on the
same Hilbert and real Schwinger data. The interface records the actual
center coefficients, not only existence of a bounded analytic function. -/
structure FirstAngularArityData {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (V : PointWord→Hilb h.reflectedTimeData) (M B : ℕ) (C : ℝ) (k : ℕ)
    (J : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ) : Prop where
  analytic : ∀ x, AnalyticOnNhd ℂ (J x) (firstAngularDomain k)
  joint : ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => J w.1 w.2)
    ((univ : Set (Fin k→SpatialGap)) ×ˢ firstAngularDomain k)
  trace : ∀ x t,(∀ i,0<t i) → J x (realVectorCutoff t)=actualRealSchwinger h t x
  bound : ∀ x e,0<e → ∀ z,z∈firstAngularDomain k →
    ‖J x (addCommonRealGap e z)‖≤stageEnvelope C B k 1*
      (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*regulator k e*(1+‖x‖))^(M*k)
  axis : ∀ (j : TimeCut k) p t,(∀ i,0<t i) → ∀ c:ℂ,0<c.re →
    J p (centerAxisTime j t c) =
      fullGap h.reflectedTimeData
        (fun a => realSharpPacket h V a (0,j.leftSpace p) (axisLeft j t))
        (fun a => realSharpPacket h V a (j.middleSpace p,j.rightSpace p) (axisRight j t)) c
  unique : ∀ x (G : (Fin k→ℂ)→ℂ), AnalyticOnNhd ℂ G (firstAngularDomain k) →
    (∀ t,(∀ i,0<t i) → G (realVectorCutoff t)=actualRealSchwinger h t x) →
    EqOn (J x) G (firstAngularDomain k)

private theorem native_real_advance {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    (m : ℕ) (a b : ℝ≥0) (ha : 0<a) (p : PacketSpace m) (t : Fin m→ℝ)
    (ht : ∀ i,0<t i) : realSharpPacket h V (a+b) p t =
      intrinsicT_reflected h.reflectedTimeData b (realSharpPacket h V a p t) :=
  hV.advance a b p t ha ht

private theorem native_real_cut_gram {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    (m n : ℕ) (a : ℝ≥0) (ha : 0<a)
    (p : PacketSpace m) (q : PacketSpace n) (t : Fin m→ℝ) (v : Fin n→ℝ)
    (ht : ∀ i,0<t i) (hv : ∀ i,0<v i) :
    inner ℂ (realSharpPacket h V a p t) (realSharpPacket h V a q v) =
      actualRealSchwinger h (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v))
        (independentCutSpace p.2 (q.1-p.1) q.2) := by
  simpa only [independentCutSpace,two_mul] using hV.gram a a p q t v ha ha ht hv

private theorem native_real_fixed_anchor_continuous {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    (m : ℕ) (a : ℝ≥0) (ha : 0<a) :
    ContinuousOn (fun w : PacketSpace m×(Fin m→ℝ) => realSharpPacket h V a w.1 w.2)
      ((univ : Set (PacketSpace m)) ×ˢ positiveRealCutoffs m) := by
  let L : PacketSpace m×(Fin m→ℝ)→ℝ≥0×PacketSpace m×(Fin m→ℝ) := fun w => (a,w)
  have hL : Continuous L := continuous_const.prodMk continuous_id
  have hMap : MapsTo L ((univ : Set (PacketSpace m)) ×ˢ positiveRealCutoffs m)
      (Ioi (0:ℝ≥0) ×ˢ ((univ : Set (PacketSpace m)) ×ˢ positiveRealCutoffs m)) :=
    fun _ hw => ⟨ha,hw⟩
  exact (hV.joint_cont m).comp hL.continuousOn hMap

private theorem native_real_parameter_continuous {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (k : ℕ) (t : Fin k→ℝ) (ht : ∀ i,0<t i) :
    Continuous (fun x : Fin k→SpatialGap => actualRealSchwinger h t x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let L : (Fin k→SpatialGap)→(Fin k→ℝ)×(Fin k→SpatialGap) := fun y => (t,y)
  have hL : Continuous L := continuous_const.prodMk continuous_id
  have hAt : AnalyticAt ℝ
      (fun w : (Fin k→ℝ)×(Fin k→SpatialGap) => actualRealSchwinger h w.1 w.2) (t,x) :=
    actualRealSchwinger_analytic h k (t,x) ⟨ht,mem_univ x⟩
  have hc : ContinuousAt
      (fun w : (Fin k→ℝ)×(Fin k→SpatialGap) => actualRealSchwinger h w.1 w.2) (t,x) :=
    hAt.continuousAt
  exact hc.comp (hL.continuousAt (x:=x))

set_option maxHeartbeats 300000 in
/-- Instantiate the angular continuation at one arity using only the actual
sharp real packets and the already obtained real-stage growth constants. -/
private theorem actual_first_angular_arity {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {M B : ℕ} {C : ℝ} (hC : 0<C)
    (hOld : ∀ k,0<k → ∀ (t : Fin k→ℝ) (x : Fin k→SpatialGap), (∀ i,0<t i) →
      ∀ ε : ℝ, 0<ε →
      ‖actualRealSchwinger h (fun i => t i+ε) x‖≤
        C^k*(k:ℝ)^(B*k)*(realStageNormalizer (fun i => t i+ε) x ε)^(M*k))
    {k : ℕ} (hk : 0<k) :
    ∃ J : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ, FirstAngularArityData h V M B C k J := by
  obtain ⟨J,hJa,hJc,hJr,hJb,hJaxis⟩ := actual_OS_first_stage_from_real
    (k:=k) h.reflectedTimeData hC.le B M
    (fun k x t => actualRealSchwinger h t x) (native_real_parameter_continuous h)
    (fun d hd x t ht e he => by
      simpa only [realStageNormalizer,regulator] using hOld d hd t x ht e he)
    (fun _ a p t => realSharpPacket h V a p t)
    (native_real_advance h hV) (native_real_fixed_anchor_continuous h hV)
    (native_real_cut_gram h hV) hk
  refine ⟨J,⟨hJa,hJc,hJr,hJb,hJaxis,?_⟩⟩
  intro x G hG hGr
  exact firstAngularDomain_unique (hJa x) hG
    (fun t ht => (hJr x t ht).trans (hGr t ht).symm)

/-- The actual first positive angular continuation of the original scalar
OS data. The same constants work at all positive arities, using the native
packets, density and real-stage estimate constructed from E0-prime,
E1 and E2. -/
theorem corrected_OS_first_angular_stage {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V) :
    ∃ (M B : ℕ) (C : ℝ), 0<M ∧ 0<C ∧
      ∃ J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ,
        ∀ k,0<k → FirstAngularArityData h V M B C k (J k) := by
  obtain ⟨M,B,C,hM,hC,hOld⟩ := corrected_OS_real_stage_zero h
  have H (k : ℕ) (hk : 0<k) :
      ∃ J : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ, FirstAngularArityData h V M B C k J :=
    actual_first_angular_arity h hV hC hOld hk
  let J (k : ℕ) : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ :=
    if hk : 0<k then Classical.choose (H k hk) else 0
  refine ⟨M,B,C,hM,hC,J,?_⟩
  intro k hk
  rw [show J k=Classical.choose (H k hk) by simp only [J,dif_pos hk]]
  exact Classical.choose_spec (H k hk)

/-- First angular stage directly for one original collision-flat family.
The canonical real-data and Hilbert packet conclusions are retained so
subsequent angular stages continue the same Schwinger functional. -/
theorem primitive_OS_first_angular_stage {S : FlatScalarFamily} (hS : FlatScalarOSAnalyticInput S) :
    ∃ (F : ScalarFamily) (h : ScalarOSAnalyticInput F) (V : PointWord→Hilb h.reflectedTimeData)
      (M B : ℕ) (C : ℝ) (J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ),
      PrimitiveOSRealSliceData S h ∧ NativeRealPacketsData h V ∧ 0<M ∧ 0<C ∧
        ∀ k,0<k → FirstAngularArityData h V M B C k (J k) := by
  obtain ⟨F,h,V,hReal,hV⟩ := primitive_OS_native_real_stage hS
  obtain ⟨M,B,C,hM,hC,J,hJ⟩ := corrected_OS_first_angular_stage h hV
  exact ⟨F,h,V,M,B,C,J,hReal,hV,hM,hC,hJ⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
