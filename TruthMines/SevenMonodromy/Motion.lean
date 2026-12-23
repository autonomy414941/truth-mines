module

public import TruthMines.SevenMonodromy.Automorphy
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Moving any period into an open set

Half-turns in positive ternary vectors act transitively on the upper
half-plane. The centres whose coordinates in the original ternary
basis are rational are dense. These can be used even for a prescribed
period at a Picard jump.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

/-- In coordinates a = x₀+x₁, b = x₀−x₁, c = x₂, take a = 1 and solve
zw − c(z+w) + b = 0 over the reals. -/
theorem between {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ∃ x : Fin 3 → ℝ, 0 < discriminant x ∧ half x z = w := by
  let d := z.im + w.im
  let c := (z.re*w.im + z.im*w.re) / d
  let b := c*(z.re+w.re) - (z.re*w.re - z.im*w.im)
  let x : Fin 3 → ℝ := ![(1+b)/2, (1-b)/2, c]
  have hd : 0 < d := add_pos hz hw
  have hm : discriminant x = z.im*w.im * (1 + ((z.re-w.re)/d)^2) := by
    simp [discriminant, x, b, c]
    field_simp
    unfold d
    ring
  have hx : 0 < discriminant x := by rw [hm]; positivity
  have hc : c*(z.im + w.im) = z.re*w.im + z.im*w.re :=
    div_mul_cancel₀ _ hd.ne'
  have a : x 0 + x 1 = 1 := by simp [x]; ring
  have a' : x 0 - x 1 = b := by simp [x]; ring
  refine ⟨x,hx,?_⟩
  rw [half, div_eq_iff (den_nonzero hx hz), num, den, ← Complex.ofReal_add,
    ← Complex.ofReal_sub, a, a', Complex.ofReal_one, one_mul]
  change (c : ℂ) * z - b = w * (z - c)
  apply Complex.ext
  · simp [b]; ring
  · simp
    linear_combination hc

def frameEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.ofBijective (frame α s r)
    ⟨frame_injective (sub_pos.mpr alpha_gt).ne' s_pos.ne' r_pos.ne', frame_onto⟩

def rationalCentre (v : Fin 3 → ℚ) : Fin 3 → ℝ := frameEquiv.symm (fun i => (v i : ℝ))

theorem centres_dense : DenseRange rationalCentre := by
  have hd : DenseRange (fun v : Fin 3 → ℚ => fun i => (v i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin 3 => (Rat.cast : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  exact frameEquiv.symm.surjective.denseRange.comp hd
    frameEquiv.symm.toLinearMap.continuous_of_finiteDimensional

theorem move_rational {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    {G : Set ℂ} (ho : IsOpen G) (hg : w ∈ G) :
    ∃ v : Fin 3 → ℚ, 0 < discriminant (rationalCentre v) ∧ half (rationalCentre v) z ∈ G := by
  obtain ⟨x,hx,he⟩ := between hz hw
  have hd : ContinuousAt discriminant x := by unfold discriminant; fun_prop
  have hn : den x z ≠ 0 := den_nonzero hx hz
  have hf : ContinuousAt (fun y => half y z) x := by
    unfold half
    exact ContinuousAt.div (by unfold num; fun_prop) (by unfold den; fun_prop) hn
  have hs : {y | 0 < discriminant y ∧ half y z ∈ G} ∈ nhds x :=
    Filter.inter_mem (hd (Ioi_mem_nhds hx)) (hf (ho.mem_nhds (show half x z ∈ G by rwa [he])))
  obtain ⟨_,hy,⟨v,rfl⟩⟩ := mem_closure_iff_nhds.mp (centres_dense x) _ hs
  exact ⟨v,hy⟩

end Period

end

end TruthMines.SevenMonodromy
