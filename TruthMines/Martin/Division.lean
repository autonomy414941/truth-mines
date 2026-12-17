module

public import TruthMines.Martin.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Division by a nonzero binary series onto an open subgroup -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


def quotient (r : ℕ) (u v : Stream) : Stream :=
  Nat.strongRec (motive:=fun _ => Bit) (fun n rec =>
    v (r+n) - ∑ i ∈ Finset.range n,
      (if h : i < n then rec i h else 0) * u (r+n-i))

theorem quotient_apply (r : ℕ) (u v : Stream) (n : ℕ) :
    quotient r u v n =
      v (r+n) - ∑ i ∈ Finset.range n, quotient r u v i * u (r+n-i) := by
  conv_lhs => unfold quotient; rw [Nat.strongRec_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi)]
  rfl

theorem divides {r : ℕ} {u v : Stream} (hu : ∀ i < r, u i = 0) (hu' : u r = 1)
    (hv : ∀ i < r, v i = 0) : mult (quotient r u v) u = v := by
  funext k
  by_cases hk : k < r
  · rw [hv k hk]
    exact Finset.sum_eq_zero fun i _ => by rw [hu (k-i) (by omega), mul_zero]
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk)
    let f i := quotient r u v i * u (r+n-i)
    have he : ∑ i ∈ Finset.range (n+1), f i = ∑ i ∈ Finset.range (r+n+1), f i := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i hi hi'
      simp only [Finset.mem_range] at hi hi'
      simp [f,hu (r+n-i) (by omega)]
    change ∑ i ∈ Finset.range (r+n+1), f i = _
    rw [← he, Finset.sum_range_succ]
    unfold f
    rw [Nat.add_sub_cancel, hu',mul_one,quotient_apply r u v n,add_sub_cancel]

theorem mult_add_left (a b x : Stream) : mult (a+b) x = mult a x + mult b x := by
  funext k
  simp [mult,add_mul,Finset.sum_add_distrib]

theorem mult_sub_right (a x y : Stream) : mult a (x-y) = mult a x - mult a y := by
  funext k
  simp [mult,mul_sub,Finset.sum_sub_distrib]

def draw (x y : Stream) (d : Params) : Params :=
  (mult d.1 x + d.2, mult d.1 y + d.2)

theorem draw_add (x y : Stream) (d e : Params) : draw x y (d+e) = draw x y d + draw x y e := by
  ext <;> simp [draw,mult_add_left] <;> abel

theorem draw_range {x y : Stream} (h : x ≠ y) :
    ∃ r : ℕ, ∀ b : Params, cut r b.1 = cut r b.2 → ∃ d : Params, draw x y d = b := by
  have hn : ∃ i, (x-y) i ≠ 0 := Function.ne_iff.mp (sub_ne_zero.mpr h)
  let r := Nat.find hn
  have hr : (x-y) r = 1 := (bit_cases _).resolve_left (Nat.find_spec hn)
  have he (i : ℕ) (hi : i < r) : (x-y) i = 0 := not_not.mp (Nat.find_min hn hi)
  refine ⟨r,?_⟩
  intro b hb
  have hf (i : ℕ) (hi : i < r) : (b.1-b.2) i = 0 := sub_eq_zero.mpr (congrFun hb ⟨i,hi⟩)
  let a := quotient r (x-y) (b.1-b.2)
  have hu : mult a (x-y) = b.1-b.2 := divides he hr hf
  rw [mult_sub_right] at hu
  refine ⟨(a,b.2 - mult a y),Prod.ext ?_ (add_sub_cancel _ _)⟩
  change mult a x + (b.2-mult a y) = b.1
  rw [add_sub_left_comm, hu,add_sub_cancel]

theorem cut_continuous (n : ℕ) : Continuous (cut n) :=
  continuous_pi fun i => continuous_apply i.val

theorem prefix_agree_pos (r : ℕ) : noise {b : Params | cut r b.1 = cut r b.2} ≠ 0 := by
  let V := cut r ⁻¹' ({0} : Set (Word r))
  have ho : IsOpen V := (isOpen_discrete _).preimage (cut_continuous r)
  have hp := ho.measure_pos coins ⟨0,rfl⟩
  have h : V ×ˢ V ⊆ {b : Params | cut r b.1 = cut r b.2} :=
    fun _ hb => (show _ = (0:Word r) from hb.1).trans (Eq.symm hb.2)
  exact (lt_of_lt_of_le (by rw [Measure.prod_prod]; exact pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' hp.ne')) (measure_mono h)).ne'

theorem draw_ae {x y : Stream} (h : x ≠ y) {E : Set Params}
    (hm : MeasurableSet E) (he : ∀ᵐ b ∂noise, b ∈ E) :
    ∀ᵐ d ∂noise, draw x y d ∈ E := by
  obtain ⟨r,hr⟩ := draw_range h
  have := prod_invariant coins coins
  have md : Measurable (draw x y) :=
    ((mmult measurable_fst measurable_const).add measurable_snd).prodMk
      ((mmult measurable_fst measurable_const).add measurable_snd)
  apply affine_ae md (prefix_agree_pos r) _ hm he
  intro b hb
  obtain ⟨d,rfl⟩ := hr b hb
  exact ⟨d,fun a => draw_add _ _ a d⟩

end TruthMines.Martin
