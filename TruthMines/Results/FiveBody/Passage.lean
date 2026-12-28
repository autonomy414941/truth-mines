module

public import TruthMines.Results.FiveBody.UniqueClosest
public import TruthMines.Results.FiveBody.Reduction

/-!
# Specializing the visit conditions to a stopped trajectory

Here U is the upper speed of singles and group centers in units of v.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

structure Passage (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι)
    (a b Q v U E : ℝ) : Prop where
  regular : Regular M q u (Icc a b)
  energy : ∀ t ∈ Icc a b, |totalEnergy M (q t) (u t)| ≤ E
  isolated : ∀ t ∈ Icc a b, (labeled q u p).Isolated (labelMasses M hm p) Q t
  outer : ∀ t ∈ Icc a b, (labeled q u p).OuterSpeeds (labelMasses M hm p) (U*v) t
  speed : ∀ t ∈ Icc a b, (labeled q u p).Closest (labelMasses M hm p) t →
    (labeled q u p).Speeds (labelMasses M hm p) (U*v) t
  entry : (labeled q u p).size (labelMasses M hm p) a = 2 ∨
    (labeled q u p).clearance₃ (labelMasses M hm p) a = Q

abbrev visitTimes (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (Q T : ℝ) :=
  visitRegion ((labeled q u p).size (labelMasses M hm p))
    ((labeled q u p).clearance₃ (labelMasses M hm p)) Q T

def Enters (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (Q a : ℝ) :=
  (labeled q u p).size (labelMasses M hm p) a = 2 ∨
    (labeled q u p).clearance₃ (labelMasses M hm p) a = Q

theorem Stopped.passage [DecidableEq ι] {A B : ℝ} (h : Stopped hm A B v T q u)
    (hp : Parameters hm A B U) (hv : 0 < v) (hz : Box M E (q 0,u 0))
    (hQ : ∀ f, 4*(labelMasses M hm f).extent ≤ Q) (hd : 2*(1/v^2) ≤ Q)
    (hs : Icc a b ⊆ visitTimes hm p q u Q T) (he : Enters hm p q u Q a)
    (r : Fin 3 ≃ Fin 3) : Passage hm (reorder p r) q u a b Q v U E := by
  have ht : Icc a b ⊆ Icc 0 T := fun s hu => (hs hu).1
  have hi (s) (hu : s ∈ Icc a b) :
      (labeled q u (reorder p r)).Isolated (labelMasses M hm (reorder p r)) Q s :=
    ⟨by rw [re_size]; exact (hs hu).2.1,by rw [re_gap]; exact (hs hu).2.2,hQ _⟩
  refine ⟨h.regular.mono ht,?_,hi,?_,?_,?_⟩
  · intro s hu
    rw [h.regular.conserve_energy (ht hu)]
    exact hz.energy
  · intro s hu
    exact (h.guard hp hv s (ht hu)).outer_speeds _ (hp.speed_cap hv)
      (hi s hu).size (hi s hu).gap (fun _ => hQ _) hd
  · intro s hu hc
    exact (h.guard hp hv s (ht hu)).visit_speeds _ (hp.speed_cap hv) (hi s hu) hd hc
  · rw [re_size,re_gap]
    exact he

namespace Passage

lemma newton (h : Passage hm p q u a b Q v U E) (t : ℝ) (ht : t ∈ Icc a b) :
    (labeled q u p).Newton (labelMasses M hm p) t := h.regular.newton hm p ht

lemma torque (h : Passage hm p q u a b Q v U E) {s : ℝ}
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    let m := labelMasses M hm p
    let X := labeled q u p
    ‖X.rotation m t-X.rotation m s‖ ≤ (b-a)*(88*m.outer.total/Q^3) :=
  System.visit_torque h.newton h.isolated ht hs

lemma size_deriv (h : Passage hm p q u a b Q v U E) (t : ℝ) (ht : t ∈ Icc a b) :
    let m := labelMasses M hm p
    let X := labeled q u p
    HasDerivAt (X.size m) (X.rate m t) t :=
  (h.newton t ht).size_deriv (h.regular.binary_ne p ht)

lemma rate_cont (h : Passage hm p q u a b Q v U E) :
    ContinuousOn ((labeled q u p).rate (labelMasses M hm p)) (Icc a b) :=
  fun _ ht => ((h.newton _ ht).rate_cont (h.regular.binary_ne p ht)).continuousWithinAt

end Passage
end TruthMines.FiveBody
