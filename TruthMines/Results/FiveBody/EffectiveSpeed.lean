module

public import TruthMines.Results.FiveBody.SlabPayments

/-!
# Effective speed of a triple and two exterior singles

The violent motion inside the closest binary is excluded. Multiplying
the kinetic estimate by the pair separation still controls this speed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

def effective (X : System) (m : Masses) (t : ℝ) :=
  max 1 (max (max ‖(X.binary m).u t‖ ‖X.third.u t‖) (max ‖X.left.u t‖ ‖X.right.u t‖))

variable {X : System} {m : Masses} {t V : ℝ}

lemma effective_one (X : System) (m : Masses) (t : ℝ) : 1 ≤ X.effective m t :=
  le_max_left _ _

lemma effective_speeds (X : System) (m : Masses) (t : ℝ) : X.Speeds m (X.effective m t) t := by
  unfold effective
  constructor <;> simp [le_max_iff]

lemma Speeds.effective_le (h : X.Speeds m V t) (hv : 1 ≤ V) : X.effective m t ≤ V :=
  max_le hv (max_le (max_le h.first h.third) (max_le h.left h.right))

lemma Speeds.mono (h : X.Speeds m V t) {W : ℝ} (hv : V ≤ W) : X.Speeds m W t :=
  ⟨h.first.trans hv,h.third.trans hv,h.left.trans hv,h.right.trans hv⟩

end System
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

open PhaseChange Real

lemma kinetic_single (hm : ∀ i, 0 < M i) (z : Config ι) (i : ι) :
    M i / 2 * ‖z i‖^2 ≤ kinetic M z :=
  Finset.single_le_sum (f := fun j => M j/2 * ‖z j‖^2)
    (fun j _ => mul_nonneg (half_pos (hm j)).le (sq_nonneg _)) (Finset.mem_univ i)

lemma bounded_core {X : System} {m : Masses} {V : ℝ}
    (hv : 0 < V) (hf : 0 < F)
    (hx : ‖X.x.q t‖ * V^2 ≤ F) (hz : ‖X.x.q t‖ * ‖X.innerMomentum m t‖^2 ≤ F) :
    Core X m t (F/V^2) (F/V) := by
  have hr := (le_div_iff₀ (by positivity)).mpr hx
  refine ⟨hr,le_of_sq_le_sq ?_ (by positivity)⟩
  calc
    _ = ‖X.x.q t‖ * (‖X.x.q t‖ * ‖X.innerMomentum m t‖^2) := by ring
    _ ≤ F/V^2 * F := by gcongr
    _ = _ := by ring

def CoreCap (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E F : ℝ) :=
  let m := labelMasses M hm p
  m.extent ≤ F ∧ momentumLimit hm p E ≤ F ∧
  ∀ i, (E*m.extent + (∑ j, M j)^2/2)/(M i / 2) ≤ F

lemma core_cap_eventually (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E : ℝ) :
    ∀ᶠ F in atTop, CoreCap hm p E F :=
  (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
    (eventually_all.mpr fun _ => eventually_ge_atTop _))

lemma effective_core (hb : CoreCap hm p E F)
    (hi : (labeled q u p).Isolated (labelMasses M hm p) k t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hx : (labeled q u p).x.q t ≠ 0) (he : |totalEnergy M (q t) (u t)| ≤ E) :
    let m := labelMasses M hm p
    let X := labeled q u p
    let V := X.effective m t
    Core X m t (F/V^2) (F/V) := by
  let m := labelMasses M hm p
  let X := labeled q u p
  let R := ‖X.x.q t‖
  have hr : 0 < R := norm_pos_iff.mpr hx
  have hf := m.extent_pos.trans_le hb.1
  have hy : R ≤ m.extent := (System.extent_bound hi.size).1
  have hh := kinetic_separated hm (labeled_separation hm p hi hc) hr hy he
  refine bounded_core (zero_lt_one.trans_le (X.effective_one m t)) hf ?_
    ((labeled_momentum hm p hi hc hx he).2.trans hb.2.1)
  have hu (i : ι) : ‖u t i‖ ≤ √(F/R) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hr]
    refine le_trans ?_ (hb.2.2 i)
    rw [le_div_iff₀' (half_pos (hm i)),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (kinetic_single hm _ i) hr.le).trans hh
  have hs : X.Speeds m (√(F/R)) t :=
    ⟨m.pair.center_norm (hu _) (hu _),hu _,hu _,hu _⟩
  have hw : 1 ≤ √(F/R) := Real.le_sqrt_of_sq_le (by simpa using (one_le_div hr).mpr (hy.trans hb.1))
  apply (le_div_iff₀' hr).mp
  exact (pow_le_pow_left₀ (zero_le_one.trans (X.effective_one m t))
    (hs.effective_le hw) 2).trans_eq (Real.sq_sqrt (by positivity))

end TruthMines.FiveBody
