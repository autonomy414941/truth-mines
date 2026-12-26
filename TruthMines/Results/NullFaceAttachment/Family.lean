module

public import TruthMines.Results.NullFaceAttachment.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Dependence of a whole family of lifted endpoints -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

variable {O : Set Event} {f : Event → Event} {a b : Event}

lemma restricted_local (ho : IsOpen O) (hf : IsLocalHomeomorphOn f O) :
    IsLocalHomeomorph (fun p : O => f p) :=
  isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (hf.comp (ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
      (fun p _ => p.property))

lemma same_lift {X : Type*} [TopologicalSpace X] {A : Set X}
    {p q : X → Event} {x : X} (ho : IsOpen O) (hf : IsLocalHomeomorphOn f O)
    (ha : IsPreconnected A) (hp : ContinuousOn p A) (hq : ContinuousOn q A)
    (hl : MapsTo p A O) (hl' : MapsTo q A O) (he : EqOn (f ∘ p) (f ∘ q) A)
    (hx : x ∈ A) (he' : p x = q x) : EqOn p q A := by
  let F : A → O := fun x => ⟨p x,hl x.property⟩
  let G : A → O := fun x => ⟨q x,hl' x.property⟩
  have hF : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp hp).subtype_mk _
  have hG : Continuous G :=
    (continuousOn_iff_continuous_domRestrict.mp hq).subtype_mk _
  let := isPreconnected_iff_preconnectedSpace.mp ha
  have hFG : F = G := (T2Space.isSeparatedMap _).eq_of_comp_eq
    (restricted_local ho hf).isLocallyInjective hF hG (funext fun x => he x.property)
    ⟨x,hx⟩ (Subtype.ext he')
  intro y hy
  exact congrArg Subtype.val (congrFun hFG ⟨y,hy⟩)

def path (a b : Event) (s : ℝ) : Event := a + s • (b - a)

@[simp] lemma path_start (a b : Event) : path a b 0 = a := by simp [path]
@[simp] lemma path_end (a b : Event) : path a b 1 = b := by simp [path]
@[simp] lemma path_const (a : Event) (s : ℝ) : path a a s = a := by simp [path]

lemma path_cont (a b : Event) : Continuous (path a b) :=
  continuous_const.add (continuous_id.smul continuous_const)

lemma path_speed (a b : Event) (t : ℝ) : HasDerivAt (path a b) (b - a) t := by
  have h := ((hasDerivAt_id' t).smul_const (b - a)).const_add a
  rw [one_smul] at h
  exact h

lemma family {A : Set Event} {p : Event} (ho : IsOpen O) (hf : IsLocalHomeomorphOn f O)
    (h : ∀ b ∈ A, ∃ q, Lift f O p (path a b) 1 q) :
    ∃ S : Event → Event, ContinuousOn S A ∧
      ∀ b ∈ A, ∃ q, Lift f O p (path a b) 1 q ∧ S b = q 1 := by
  classical
  choose! q hq using h
  refine ⟨fun b => q b 1,?_,fun b hb => ⟨q b,hq b hb,rfl⟩⟩
  let F : C(unitInterval × A, Event) := ⟨fun z => path a z.2 z.1, by
    unfold path
    fun_prop⟩
  let G : unitInterval × A → O := fun z =>
    ⟨q z.2 z.1,(hq z.2 z.2.property).loc z.1.property⟩
  have he : (fun x : O => f x) ∘ G = F := funext fun z =>
    (hq _ z.2.property).eqn _ z.1.property
  have hg : Continuous G := by
    apply (restricted_local ho hf).continuous_lift (T2Space.isSeparatedMap _) F he
    · apply continuous_induced_rng.mpr
      apply (continuous_const : Continuous (fun _ : A => p)).congr
      exact fun b => (hq _ b.property).start.symm
    · intro b
      apply continuous_induced_rng.mpr
      exact continuousOn_iff_continuous_domRestrict.mp (hq _ b.property).cont
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (hg.comp (continuous_const.prodMk continuous_id :
    Continuous (fun b : A => ((1 : unitInterval),b))))

end TruthMines.Results.NullFaceAttachment
