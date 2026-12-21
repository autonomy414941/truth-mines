module

public import TruthMines.VacuumApparentHorizonPenrose.IntervalComparison
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# A posteriori validation of a chain of polynomial segments

The hypotheses for a segment concern only polynomial data, the explicit
vector field, and its Jacobian on a box. They do not mention the solution.
The proof propagates the affine error faces in the normalized direction of
integration, including for decreasing values of the original coordinate.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


namespace Enclosure

def rhs (ρ : ℝ) (y : AxVec5) : AxVec5 :=
  axRawRHS ρ (y 0) (y 1) (y 2) (y 3) (y 4)

def coreBox (y : AxVec5) : Prop :=
  7 / 50 ≤ y 0 ∧ |y 1| ≤ 4 ∧ |y 2| ≤ 15 ∧ |y 3| ≤ 30 ∧ |y 4| ≤ 10

lemma deriv_on_box {ρ : ℝ} (hy : coreBox (axState ρ)) :
    HasDerivAt axState (rhs ρ (axState ρ)) ρ := by
  obtain ⟨hr,hp,hd,hq,hb⟩ := hy
  exact hasDerivAt_axState_unclamped
    ((show (1 : ℝ)/10 ≤ 7/50 by norm_num).trans hr) hp hd hq hb

/-- The center, two error radii, larger box radii, defects and signed row bounds. -/
structure Segment (a b : ℝ) where
  P : Fin 5 → Polynomial ℝ
  A : AxVec5
  B : AxVec5
  W : AxVec5
  R : AxVec5
  D : AxVec5
  L : Fin 5 → AxVec5

def time (a b s : ℝ) := a + (b - a) * s

@[simp] lemma time_zero (a b : ℝ) : time a b 0 = a := by simp [time]
@[simp] lemma time_one (a b : ℝ) : time a b 1 = b := by unfold time; ring

lemma time_deriv (a b s : ℝ) : HasDerivAt (time a b) (b-a) s := by
  unfold time
  simpa only [mul_one] using (((hasDerivAt_id' s).const_mul (b-a)).const_add a)

namespace Segment

variable {a b : ℝ} (T : Segment a b)

def center (s : ℝ) : AxVec5 := fun i => (T.P i).eval s
def radius (s : ℝ) : AxVec5 := fun i => T.A i + (T.B i - T.A i) * s
def field (a b s : ℝ) (i : Fin 5) (y : AxVec5) := (b-a) * rhs (time a b s) y i
def budget (i : Fin 5) := T.R i + offSum i (T.L i) T.W

def interiorAt (s : ℝ) (y : AxVec5) : Prop := ∀ i, |y i - T.center s i| < T.radius s i
def atEnd : Set AxVec5 := {y | inBox (T.center 1) (T.radius 1) y}

/-- Every condition tests a scalar inequality or a local box, independently
    of the solution. `Q` describes the queries to be proved along the trajectory. -/
structure Valid (Q : ℝ → AxVec5 → Prop) : Prop where
  start : ∀ i, T.A i ≤ T.W i
  stop : ∀ i, T.B i ≤ T.W i
  defect : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
    |field a b s i (T.center s) - (T.P i).derivative.eval s| ≤ T.R i
  jac : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, rowBounds (field a b s i) (T.center s) T.W i (T.D i) (T.L i)
  left : ∀ i, T.D i * T.A i + T.budget i < T.B i - T.A i
  right : ∀ i, T.D i * T.B i + T.budget i < T.B i - T.A i
  query : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, inBox (T.center s) (T.radius s) y →
    coreBox y ∧ Q (time a b s) y

variable {T} {Q : ℝ → AxVec5 → Prop}

private lemma affine_le {x y z s : ℝ} (hx : x ≤ z) (hy : y ≤ z) (hs : s ∈ Icc (0 : ℝ) 1) :
    x + (y - x) * s ≤ z := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hs.2),
    mul_nonneg (sub_nonneg.mpr hy) hs.1]

lemma Valid.radius_le (h : T.Valid Q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 5) :
    T.radius s i ≤ T.W i := affine_le (h.start i) (h.stop i) hs

lemma Valid.margin (h : T.Valid Q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 5) :
    T.D i * T.radius s i + T.budget i < T.B i - T.A i := by
  let x := T.D i * T.A i + T.budget i
  let y := T.D i * T.B i + T.budget i
  have hm : max x y < T.B i - T.A i := max_lt (h.left i) (h.right i)
  refine lt_of_le_of_lt ?_ hm
  have he : T.D i * T.radius s i + T.budget i = x + (y - x) * s := by
    unfold x y radius
    ring
  rw [he]
  exact affine_le (le_max_left _ _) (le_max_right _ _) hs

private def dir (b : Bool) : ℝ := if b then 1 else -1

private def face (T : Segment a b) (j : Fin 5 × Bool) (s : ℝ) : ℝ :=
  dir j.2 * (axState (time a b s) j.1 - T.center s j.1) - T.radius s j.1

private lemma face_closed {s : ℝ} (h : ∀ j, face T j s ≤ 0) :
    inBox (T.center s) (T.radius s) (axState (time a b s)) := by
  intro i
  have hm := h (i,false)
  have hp := h (i,true)
  simp only [face,dir,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sub_nonpos] at hm hp
  exact abs_le.mpr ⟨neg_le.mp hm,hp⟩

private lemma face_inward (h : T.Valid Q) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : inBox (T.center s) (T.radius s) (axState (time a b s)))
    (j : Fin 5 × Bool) (he : face T j s = 0) :
    ∃ d < (0 : ℝ), HasDerivAt (face T j) d s := by
  let i := j.1
  let σ := dir j.2
  let y := axState (time a b s)
  have hsg : |σ| = 1 := by dsimp [σ,dir]; split <;> norm_num
  have hface : σ * (y i - T.center s i) = T.radius s i := sub_eq_zero.mp he
  have hpos : 0 ≤ σ * (y i - T.center s i) :=
    ((abs_nonneg _).trans (hy i)).trans hface.ge
  have hyn : inBox (T.center s) T.W y := fun k => (hy k).trans (h.radius_le hs k)
  have hr := signed_row_bound (h.jac s hs i) hyn hsg hpos
  rw [hface] at hr
  have hdef : σ * (field a b s i (T.center s) - (T.P i).derivative.eval s) ≤ T.R i := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,hsg,one_mul]
    exact h.defect s hs i
  have hneg : σ * (field a b s i y - (T.P i).derivative.eval s) - (T.B i - T.A i) < 0 := by
    have hm := h.margin hs i
    unfold budget at hm
    linarith only [hr,hdef,hm]
  have hd := deriv_on_box (h.query s hs y hy).1
  have hcoord : HasDerivAt (fun t => axState (time a b t) i) (field a b s i y) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).hasFDerivAt.comp_hasDerivAt
      s (hd.scomp s (time_deriv a b s))
  have hw : HasDerivAt (fun t => T.radius t i) (T.B i - T.A i) s :=
    time_deriv _ _ s
  exact ⟨_,hneg,((hcoord.sub ((T.P i).hasDerivAt s)).const_mul σ).sub hw⟩

lemma Valid.propagate (h : T.Valid Q) (hin : T.interiorAt 0 (axState a)) :
    axState b ∈ T.atEnd ∧ ∀ t ∈ uIcc a b, coreBox (axState t) ∧ Q t (axState t) := by
  have hc (j : Fin 5 × Bool) : Continuous (face T j) := by
    have ht : Continuous (time a b) := continuous_iff_continuousAt.mpr fun s =>
      (time_deriv a b s).continuousAt
    have hy : Continuous (fun s => axState (time a b s) j.1) :=
      (continuous_apply _).comp (contDiff_axState.continuous.comp ht)
    have hw : Continuous (fun s => T.radius s j.1) := by unfold radius; fun_prop
    exact (continuous_const.mul (hy.sub (T.P j.1).continuous)).sub hw
  have h0 (j : Fin 5 × Bool) : face T j 0 < 0 := by
    rcases j with ⟨i, σ⟩
    have he := abs_lt.mp (hin i)
    cases σ <;> simp [face,dir] <;> linarith [he.1,he.2]
  have hlt := no_first_contact hc h0 fun s hs he => face_inward h s hs (face_closed he)
  have hbox := fun s (hs : s ∈ Icc (0 : ℝ) 1) => face_closed (T := T) (s := s)
    (fun j => (hlt s hs j).le)
  constructor
  · have he := hbox 1 (by simp)
    rw [time_one] at he
    exact he
  · intro t ht
    have ht' : t ∈ uIcc (time a b 0) (time a b 1) := by simpa using ht
    obtain ⟨s,hs,hst⟩ := intermediate_value_uIcc
      (show ContinuousOn (time a b) (uIcc 0 1) from fun s _ =>
        (time_deriv a b s).continuousAt.continuousWithinAt) ht'
    rw [uIcc_of_le zero_le_one] at hs
    subst t
    exact h.query s hs _ (hbox s hs)

end Segment

/-- A finite chain, starting at the exact initial value. Consecutive
    polynomial centers may differ. The entire previous terminal box must
    fit strictly between the new error faces. -/
inductive Reaches (Q : ℝ → AxVec5 → Prop) : ℝ → Set AxVec5 → Prop
  | first {b : ℝ} (T : Segment 0 b) (hv : T.Valid Q)
      (hin : T.interiorAt 0 axInitVec5) : Reaches Q b T.atEnd
  | next {a b : ℝ} {A : Set AxVec5} (prev : Reaches Q a A)
      (T : Segment a b) (hv : T.Valid Q)
      (link : ∀ y ∈ A, T.interiorAt 0 y) : Reaches Q b T.atEnd

theorem Reaches.sound {Q : ℝ → AxVec5 → Prop} {b : ℝ} {A : Set AxVec5}
    (h : Reaches Q b A) :
    axState b ∈ A ∧ ∀ t ∈ uIcc 0 b, coreBox (axState t) ∧ Q t (axState t) := by
  induction h with
  | first T hv hin => exact hv.propagate (by rwa [axState_zero])
  | @next a b A _ T hv link ih =>
    obtain ⟨he,hcover⟩ := hv.propagate (link _ ih.1)
    refine ⟨he,fun t ht => ?_⟩
    rcases uIcc_subset_uIcc_union_uIcc (b := a) ht with h1|h2
    · exact ih.2 t h1
    · exact hcover t h2

def Covered (Q : ℝ → AxVec5 → Prop) : Prop :=
  (∃ A, Reaches Q (-3) A) ∧ (∃ B, Reaches Q (7 / 2) B)

theorem Covered.sound {Q : ℝ → AxVec5 → Prop} (h : Covered Q) {t : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) (7 / 2)) : coreBox (axState t) ∧ Q t (axState t) := by
  obtain ⟨⟨_,hl⟩,⟨_,hr⟩⟩ := h
  rcases le_total t 0 with h0|h0
  · exact hl.sound.2 _ (mem_uIcc.mpr (.inr ⟨ht.1,h0⟩))
  · exact hr.sound.2 _ (mem_uIcc.mpr (.inl ⟨h0,ht.2⟩))

end Enclosure

end TruthMines.VacuumApparentHorizonPenrose
