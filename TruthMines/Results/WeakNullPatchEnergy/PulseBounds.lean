module

public import TruthMines.Results.WeakNullPatchEnergy.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform bounds and the expansion of the concentrating metric -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

namespace Concentration

open Optical

variable {p : Event}

lemma proj (x : Plane) : |x.1| ≤ ‖x‖ := norm_fst_le x

lemma w_one (hp : p ∈ slab) : |w p| ≤ 1 := (w_small hp).trans κle

lemma wx_one (hp : p ∈ slab) (x : Plane) : |w p * x.1| ≤ |x.1| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (w_one hp)

lemma b_major (hp : p ∈ slab) (x : Plane) : |B p x| ≤ 2*‖x‖ := by
  have h : |x.2| ≤ ‖x‖ := norm_snd_le x
  have h' : |x.1| ≤ ‖x‖ := norm_fst_le x
  exact (abs_add_le _ _).trans (by linarith [wx_one hp x])

lemma b_minor (hp : p ∈ slab) (x : Plane) : ‖x‖ ≤ |x.1| + |B p x| := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  refine ⟨le_add_of_nonneg_right (abs_nonneg _),?_⟩
  have h := abs_sub (B p x) (w p * x.1)
  rw [show B p x - w p * x.1 = x.2 from add_sub_cancel_right _ _] at h
  linarith [wx_one hp x]

lemma gamma_minor (hp : p ∈ slab) (x : Plane) : ‖x‖ ^ 2 ≤ 2 * pulse.γ p x x := by
  rw [gamma_eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (b_minor hp x) 2).trans ?_
  nlinarith only [sq_abs x.1,sq_abs (B p x),sq_nonneg (|x.1| - |B p x|)]

lemma gamma_major (hp : p ∈ slab) (x y : Plane) : |pulse.γ p x y| ≤ 5*‖x‖*‖y‖ := by
  rw [gamma_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h : |x.1| * |y.1| ≤ ‖x‖*‖y‖ :=
    mul_le_mul (proj _) (proj _) (abs_nonneg _) (norm_nonneg _)
  exact (add_le_add h (mul_le_mul (b_major hp x) (b_major hp y)
    (abs_nonneg _) (by positivity))).trans_eq (by ring)

lemma q_major (hp : p ∈ slab) (x y : Plane) :
    |pulse.Q p x y| ≤ |wv p| * ‖x‖ * ‖y‖ := by
  have h (a b : Plane) : |a.1 * B p b| ≤ ‖a‖ * (2*‖b‖) := by
    rw [abs_mul]
    exact mul_le_mul (proj _) (b_major hp _) (abs_nonneg _) (norm_nonneg _)
  rw [q_eq,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (h x y) (h y x)))
    (by positivity : 0 ≤ |wv p|/4)).trans_eq (by ring)

lemma aa (hp : p ∈ slab) (x y : Plane) :
    ‖pulse.Γ p (ang x) (ang y) - pulse.Q p x y • U‖ ≤ 10 * ‖x‖ * ‖y‖ := by
  have he : pulse.Γ p (ang x) (ang y) - pulse.Q p x y • U =
      (wx p * x.1 * y.1) • ang ey := by
    rw [christ_eq,q_eq]
    ext <;> simp [ang,ey,U]
  rw [he,norm_smul,norm_ang,norm_ey,mul_one,Real.norm_eq_abs,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul ((wx_small hp).trans (by norm_num))
    (proj _) (abs_nonneg _) (by norm_num))
    (proj _) (abs_nonneg _) (by positivity)

lemma bounded : pulse.bounded 10 envelope := by
  intro p hp
  have hu (x : Event) : pulse.Γ p U x = 0 := by
    rw [christ_eq]
    simp [U,B]
  have ha : pulse.a = fun _ => 1 := rfl
  have hb : pulse.b = fun _ => 0 := rfl
  refine ⟨by rw [ha]; norm_num,by rw [ha]; norm_num,by rw [hb]; norm_num,?_,?_,?_,?_,?_,
    by rw [ha]; simp, by rw [hu]; simp,?_,?_,?_,?_,aa hp,?_⟩
  · intro x
    linarith [gamma_minor hp x,sq_nonneg ‖x‖]
  · intro x
    have h := (le_abs_self _).trans (gamma_major hp x x)
    nlinarith [sq_nonneg ‖x‖]
  · simp [gamma_eq,ex,B]
    have h := pow_le_pow_left₀ (abs_nonneg _) (w_small hp) 2
    norm_num [κ,sq_abs] at h
    nlinarith [sq_nonneg (w p)]
  · simp [gamma_eq,ex,ey,B]
    exact (w_small hp).trans (by norm_num [κ])
  · simp [gamma_eq,ey,B]
  · intro x
    rw [hb]
    simp
  · intro x
    rw [ha]
    simp
  · intro x
    rw [hu,norm_zero]
    positivity
  · intro x
    rw [christ_eq]
    simp
  intro x y
  exact (q_major hp x y).trans (by gcongr; exact wv_bound hp)

lemma trace_zero : pulse.expansion = fun _ => 0 := by
  funext p
  simp only [expansion,gamma_eq,q_eq,ex,ey,B]
  ring_nf

lemma admissible : pulse.admissible := by
  refine ⟨regular,null_identities,?_,10,envelope,by norm_num,
    fun _ h => envelope_le h,envelope_cont,envelope_integrable,bounded,?_⟩
  · intro ε hε
    refine ⟨1,⟨zero_lt_one,le_rfl⟩,?_⟩
    intro p _ _ i _ j _
    have he : pulse.Q p i j = pulse.Q (p.1,p.2.1,0) i j := by
      rw [q_eq,q_eq]
      rfl
    rw [he,sub_self,abs_zero]
    exact mul_nonneg hε.le (add_nonneg zero_le_one (size_nonneg _ _))
  intro p hp _
  rw [trace_zero]
  constructor
  · rw [abs_zero]
    exact zero_le_one.trans (envelope_le hp.1)
  simp
  positivity

end Concentration

end TruthMines.Results.WeakNullPatchEnergy

