module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MatrixFlow
public import TruthMines.Results.SubextremalKerrHorizonGluing.ObservedFlow

/-!
# Smooth dependence for coupled, angle-wise affine transport
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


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
