module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarRead
public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricFlow
public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarFields

/-!
# Evaluating the angular transport flow
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

/-! ## Lifting a finite matrix transport to angular Sobolev space -/

section MatrixFlow

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

abbrev State (n s : ℕ) := Fin n → H s

def action (A : Fin n → Fin n → H s) : State n s →L[ℝ] State n s :=
  ∑ i, ∑ j, (ContinuousLinearMap.single ℝ (fun _ : Fin n => H s) i).comp
    ((sphereMulCLM (s+5) (by omega) (A i j)).comp (ContinuousLinearMap.proj j))

lemma action_apply (A : Fin n → Fin n → H s) (v : State n s) (i : Fin n) :
    action A v i = ∑ j, sphereMulCLM (s+5) (by omega) (A i j) (v j) := by
  simp only [action, _root_.sum_apply, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma single_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : Y →L[ℝ] Y →L[ℝ] Y) {u : X → Y} (hu : ContDiff ℝ ∞ u) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x => (ContinuousLinearMap.single ℝ (fun _ : Fin n => Y) i).comp
      ((m (u x)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Y) j))) := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin n => Y) i
  let R : (Fin n → Y) →L[ℝ] Y := ContinuousLinearMap.proj j
  exact (contDiff_const (c := L)).clm_comp
    ((m.contDiff.comp hu).clm_comp (contDiff_const (c := R)))

lemma action_smooth {A : X → Fin n → Fin n → H s}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) :
    ContDiff ℝ ∞ (fun x => action (A x)) := by
  unfold action
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact single_smooth (Y := H s) (sphereMulCLM (s+5) (by omega)) (hA i j) i j

lemma eval_action (A : Fin n → Fin n → H s) (v : State n s) (i : Fin n) (b : Bool) (p : Pt2) :
    eval (by omega) b p (action A v i) =
      ∑ j, eval (by omega) b p (A i j) * eval (by omega) b p (v j) := by
  rw [action_apply,map_sum]
  simp only [eval_apply, evalChartH_sphereMulCLM]

def point (b : Bool) (p : Pt2) : State n s →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (eval (s := s+5) (by omega) b p).comp (ContinuousLinearMap.proj i)

lemma point_action (A : Fin n → Fin n → H s) (v : State n s) (b : Bool) (p : Pt2) :
    point b p (action A v) = fun i => ∑ j, eval (by omega) b p (A i j) * point b p v j := by
  funext i
  exact eval_action A v i b p

end MatrixFlow

/-! ## Intertwining Banach transport and the null-cylinder solver -/

section ObservedFlow

open Parametric
open TruthMines.Core.Analysis.ODE.Volterra (Path source time time_cont source_spec)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {n : ℕ}

abbrev EndVec (n : ℕ) := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)

def observe (L : Y →L[ℝ] (Fin n → ℝ)) (u : Path Y) : Path (Fin n → ℝ) :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t => L (u t), L.continuous.comp u.continuous⟩

lemma observe_equation (L : Y →L[ℝ] (Fin n → ℝ))
    (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) (t : unitInterval) (i : Fin n) :
    let u := source A F y
    observe L u t i = L y i +
      ∫ r : ℝ in 0..(t:ℝ), L (A (time r) (u (time r)) + F (time r)) i := by
  intro u
  let e : Y →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp L
  have hc : Continuous (fun r : ℝ => A (time r) (u (time r)) + F (time r)) :=
    ((A.continuous.comp time_cont).clm_apply
      (u.continuous.comp time_cont)).add (F.continuous.comp time_cont)
  change e (source A F y t) = e y + ∫ r : ℝ in 0..(t:ℝ),
    e (A (time r) (u (time r)) + F (time r))
  rw [source_spec A F y t,map_add,← e.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]

variable {lo hi a : ℝ} {B : Vec4 → EndVec n} {G : Vec4 → Fin n → ℝ}
    (ha : a ∈ Ioo lo hi) (hB : ContinuousOn B (cylH4 lo hi))
    (hG : ContinuousOn G (cylH4 lo hi)) (I : Vec4 → Fin n → ℝ)

theorem solve_of_source (L : Y →L[ℝ] (Fin n → ℝ))
    (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) {z : Vec4} (hz : z ∈ cylH4 lo hi)
    (hy : L y = I (initSlice4 a z))
    (he : ∀ (t : unitInterval) (w : Y), L (A t w + F t) =
      (z 1 - a) • (B (rayToZ4 a t z) (L w) + G (rayToZ4 a t z))) :
    solveLinearVODE ha hB hG I z = L (source A F y (1 : unitInterval)) := by
  let u := source A F y
  have hu : observe L u = source
      ((z 1 - a) • rayMapI01 lo hi a ha B hB z)
      ((z 1 - a) • rayMapI01 lo hi a ha G hG z) (I (initSlice4 a z)) := by
    apply eq_source_of_chart_integral ha hB hG I hz
    intro t i
    unfold u
    rw [observe_equation L A F y, hy, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [he]
    rfl
  unfold solveLinearVODE
  rw [← hu]
  rfl

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a₀ : X → ℝ} {A : X × ℝ → Y →L[ℝ] Y} {F : X × ℝ → Y}
    (ha₀ : ContDiff ℝ ∞ a₀) (hA : ContDiff ℝ ∞ A) (hF : ContDiff ℝ ∞ F)

theorem solve_of_flow (L : Y →L[ℝ] (Fin n → ℝ)) (y : X → Y)
    (x : X) (hx : a₀ x ∈ Ioo lo hi) {z : Vec4} (hz : z ∈ cylH4 lo hi)
    (hy : L (y x) = I (initSlice4 (a₀ x) z))
    (he : ∀ (p : Vec4), p ∈ cylH4 lo hi → p 0 = 0 → angle p = angle z →
      ∀ w : Y, L (A (x,p 1) w + F (x,p 1)) = B p (L w) + G p) :
    solveLinearVODE hx hB hG I z = L (flow ha₀ hA hF y (x,z 1)) := by
  refine solve_of_source hx hB hG I L
    (sample ha₀ hA (x,z 1)) (sample ha₀ hF (x,z 1)) (y x) hz hy ?_
  intro t w
  have h := he _ (rayToZ4_mem_cylH4 hx t.property hz) (by rw [rayToZ4_eq_mkVec4]; rfl)
    (by rw [rayToZ4_eq_mkVec4]; rfl) w
  rw [sample_apply,sample_apply,smul_apply,← smul_add,map_smul,← h]
  rw [rayToZ4_eq_mkVec4,mkVec4_one]
  rw [show (z 1 - a₀ x)*t.val+a₀ x = (1-t.val)*a₀ x+t.val*z 1 by ring]

end ObservedFlow

/-! ## Smooth dependence for coupled, angle-wise affine transport -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma family {I : Type} [Finite I] {f : I → Field X} (h : ∀ i, Rep P s (f i)) :
    ∃ U : I → X × ℝ → H s, (∀ i, ContDiff ℝ ∞ (U i)) ∧
      ∀ᶠ q in P.near X, ∀ i, f i q.1 q.2 = read P (U i) q.1 q.2 := by
  choose U hc hu using fun i => (show ∃ U : X × ℝ → H s, ContDiff ℝ ∞ U ∧
    ∀ᶠ q in P.near X, f i q.1 q.2 = read P U q.1 q.2 from h i)
  exact ⟨U,hc,eventually_all.mpr hu⟩

abbrev Vector (n : ℕ) (X : Type) := X → Vec4 → Fin n → ℝ

def VRep (P : Patch) (s : ℕ) (V : Vector n X) := ∀ i, Rep P s (fun x z => V x z i)

def MRep (P : Patch) (s : ℕ) (B : X → Vec4 → EndVec n) :=
  ∃ A : Fin n → Fin n → Field X, (∀ i j, Rep P s (A i j)) ∧
    ∀ᶠ q in P.near X, ∀ w i, B q.1 q.2 w i = ∑ j, A i j q.1 q.2 * w j

lemma MRep.matrix {A : X → Fin n → Fin n → Vec4 → ℝ}
    (h : ∀ i j, Rep P s (fun x => A x i j)) :
    MRep P s (fun x => matFinCLMField n (A x)) :=
  ⟨fun i j x => A x i j,h,Eventually.of_forall fun q w i =>
    matFinCLMField_apply (A q.1) q.2 w i⟩

lemma MRep.zero : MRep P s (fun (_ : X) _ => (0 : EndVec n)) :=
  ⟨fun _ _ _ _ => 0,fun _ _ => Rep.const 0,Eventually.of_forall fun _ _ _ => by simp⟩

lemma VRep.realize {V : Vector n X} (h : VRep P s V) :
    ∃ U : X × ℝ → State n s, ContDiff ℝ ∞ U ∧ ∀ᶠ q in P.near X,
      V q.1 q.2 = point P.chart (angle q.2) (U (q.1,q.2 1)) := by
  obtain ⟨U,hU,hu⟩ := family (f := fun i x z => V x z i) h
  refine ⟨fun q i => U i q,contDiff_pi.mpr hU,?_⟩
  filter_upwards [hu] with q hq
  exact funext hq

lemma MRep.realize {B : X → Vec4 → EndVec n} (h : MRep P s B) :
    ∃ A : X × ℝ → State n s →L[ℝ] State n s, ContDiff ℝ ∞ A ∧
      ∀ᶠ q in P.near X, ∀ w : State n s,
        point P.chart (angle q.2) (A (q.1,q.2 1) w) =
          B q.1 q.2 (point P.chart (angle q.2) w) := by
  obtain ⟨a,ha,hb⟩ := h
  obtain ⟨U,hU,hu⟩ := family (f := fun ij : Fin n × Fin n => a ij.1 ij.2)
    (P := P) (s := s) fun ij => ha ij.1 ij.2
  refine ⟨fun q => action (fun i j => U (i,j) q),action_smooth (fun i j => hU (i,j)),?_⟩
  filter_upwards [hu,hb] with q hq hk
  intro w
  funext i
  rw [point_action,hk]
  apply Finset.sum_congr rfl
  intro j _
  rw [hq (i,j)]
  rfl

/-- The proofs of solvability are local in the control. The solver itself
can use any extensions away from the characteristic face. -/
def Solves (P : Patch) (a : X → ℝ) (B : X → Vec4 → EndVec n)
    (G I V : Vector n X) : Prop :=
  ∀ᶠ x in 𝓝 (0 : X), ∃ (hx : a x ∈ Ioo P.lo P.hi)
    (hB : ContinuousOn (B x) (cylH4 P.lo P.hi))
    (hG : ContinuousOn (G x) (cylH4 P.lo P.hi)),
    ∀ z ∈ P.face, V x z = solveLinearVODE hx hB hG (I x) z

theorem transport {a : X → ℝ} {B : X → Vec4 → EndVec n} {G I V : Vector n X}
    (ha : ContDiff ℝ ∞ a) (hB : MRep P s B) (hG : VRep P s G)
    (hI : VRep P s I) (hV : Solves P a B G I V) : VRep P s V := by
  obtain ⟨A,hA,h₁⟩ := hB.realize
  obtain ⟨F,hF,h₂⟩ := hG.realize
  obtain ⟨U,hU,h₃⟩ := hI.realize
  let y := fun x => U (x,a x)
  have hy : ContDiff ℝ ∞ y := hU.comp (contDiff_id.prodMk ha)
  let W := Parametric.flow ha hA hF y
  have hW : ContDiff ℝ ∞ W := Parametric.flow_smooth ha hA hF hy
  intro i
  refine ⟨fun q => W q i, contDiff_pi.mp hW i, near_iff.mpr ?_⟩
  filter_upwards [near_iff.mp h₁,near_iff.mp h₂,near_iff.mp h₃,hV] with x h₁ h₂ h₃ hv
  obtain ⟨hx,hb,hg,he⟩ := hv
  intro z hz
  have h₀ : initSlice4 (a x) z ∈ P.face := by
    rw [initSlice4_eq_mkVec4]
    exact ⟨⟨hx,hz.1.2⟩,rfl⟩
  have hi : point P.chart (angle z) (y x) = I x (initSlice4 (a x) z) := by
    rw [h₃ _ h₀,initSlice4_eq_mkVec4]
    rfl
  have h := solve_of_flow hb hg (I x) ha hA hF (point P.chart (angle z)) y x hx hz.1 hi
  refine congrFun ((he z hz).trans (h ?_)) i
  intro p hp hu hpz w
  rw [map_add,← hpz,h₁ p ⟨hp,hu⟩,h₂ p ⟨hp,hu⟩]

end TruthMines.SubextremalKerrHorizonGluing.Collar
