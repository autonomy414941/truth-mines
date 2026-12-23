module

public import TruthMines.SevenMonodromy.Witt
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Exclusion of two eight-dimensional ambient spaces

Both 2U + ⟨−1,−1,−1,−1⟩ and 2U + ⟨−1,−1,−3,−3⟩ split
at seven. A similarity of the twisted space into either would give
a totally isotropic plane, excluded by the middle four coordinates.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Witt

def ambient (K : Type) [Field K] (d : ℤ) (v : Fin 8 → K) :=
  2*(v 0*v 1 + v 2*v 3) - v 4^2 - v 5^2 - (d:K)*(v 6^2 + v 7^2)

/-- A nonzero scale is allowed, independently of the two hyperbolic
planes in the ambient space. -/
def Fits (K : Type) [Field K] (d : ℤ) (q : Sq 6) : Prop :=
  ∃ (f : (Fin 6 → K) →ₗ[K] (Fin 8 → K)) (c : K), c ≠ 0 ∧
    ∀ x, ambient K d (f x) = c * form K q x

theorem sum_squares {d : ℤ} (hd : d = 1 ∨ d = 3) :
    ∃ a b : ℚ_[7], a^2 + b^2 = -(d : ℚ_[7]) := by
  obtain ⟨t,_,ht⟩ := Spin.parameter
  have he : (3*t)^2 = -3 := by linear_combination (3/7)*ht
  rcases hd with rfl | rfl
  · refine ⟨(1+3*t)/2,(1-3*t)/2,?_⟩
    rw [Int.cast_one]
    linear_combination he / 2
  · exact ⟨3*t,0,by norm_num [he]⟩

theorem local_exclusion {d : ℤ} (hd : d = 1 ∨ d = 3) {q : Sq 6}
    (e : Nonempty ((form ℚ_[7] splitDiag).IsometryEquiv (form ℚ_[7] q))) :
    ¬ Fits ℚ_[7] d q := by
  obtain ⟨a,b,hab⟩ := sum_squares hd
  obtain ⟨i⟩ := e
  rintro ⟨f,c,hc,h⟩
  let g : (Fin 8 → ℚ_[7]) →ₗ[ℚ_[7]] (Fin 4 → ℚ_[7]) :=
    { toFun := fun x => ![x 0, x 2, x 4 - (a*x 6 - b*x 7), x 5 - (b*x 6 + a*x 7)]
      map_add' := by intro x y; funext j; fin_cases j <;> simp <;> ring
      map_smul' := by intro r x; funext j; fin_cases j <;> simp <;> ring }
  have isotropic (v : Fin 8 → ℚ_[7]) (hv : g v = 0) : ambient ℚ_[7] d v = 0 := by
    have h₀ : v 0 = 0 := congrFun hv 0
    have h₂ : v 2 = 0 := congrFun hv 1
    have h₄ : v 4 = a*v 6 - b*v 7 := sub_eq_zero.mp (congrFun hv 2)
    have h₅ : v 5 = b*v 6 + a*v 7 := sub_eq_zero.mp (congrFun hv 3)
    rw [ambient,h₀,h₂,h₄,h₅]
    linear_combination -(v 6^2 + v 7^2)*hab
  apply no_plane (RingHom.id ℚ_[7]) (g.comp (f.comp i.toLinearEquiv.toLinearMap))
  intro x hx
  have he := isotropic (f (i x)) hx
  rw [h, i.map_app] at he
  exact (mul_eq_zero.mp he).resolve_left hc

def padic {n : ℕ} (x : Fin n → ℚ) : Fin n → ℚ_[7] := fun i => (x i : ℚ_[7])

theorem extend_fit {d : ℤ} {q : Sq 6} (h : Fits ℚ d q) : Fits ℚ_[7] d q := by
  obtain ⟨f,c,hc,hf⟩ := h
  let M := LinearMap.toMatrix' f
  let F := (M.map (Rat.castHom ℚ_[7])).mulVecLin
  have he (x) : F (padic x) = padic (f x) := by
    change M.map (Rat.castHom ℚ_[7]) *ᵥ padic x = padic (f x)
    rw [← LinearMap.toMatrix'_mulVec f x]
    funext i
    simp [mulVec, dotProduct, M, padic]
  have hd : DenseRange (padic (n := 6)) :=
    DenseRange.piMap (f := fun _ : Fin 6 => (Rat.cast : ℚ → ℚ_[7])) (fun _ => Padic.denseRange_ratCast 7)
  have eq (x : Fin 6 → ℚ) : form ℚ_[7] q (padic x) = ((form ℚ q x : ℚ) : ℚ_[7]) := by
    simp [form_apply, dotProduct, mulVec, scalar_apply, padic]
  refine ⟨F, c, by exact_mod_cast hc, fun x => ?_⟩
  apply hd.induction_on x (p := fun v => ambient ℚ_[7] d (F v) = (c : ℚ_[7]) * form ℚ_[7] q v)
  · apply isClosed_eq
    · have hcF := F.continuous_of_finiteDimensional
      unfold ambient
      fun_prop
    · simp only [form_apply, mulVec, dotProduct]
      fun_prop
  · intro v
    rw [he, eq, ← Rat.cast_mul, ← hf]
    simp [ambient, padic]

theorem outside {d : ℤ} (hd : d = 1 ∨ d = 3) (q : Sq 6)
    (h : q = atSeven ∨ q = otherSeven) : ¬Fits ℚ d q ∧ ¬Fits ℚ_[7] d q := by
  have e : ¬Fits ℚ_[7] d q := by
    apply local_exclusion hd
    rcases h with rfl | rfl
    · exact atSeven_normal _
    · exact otherSeven_normal _
  exact ⟨fun h => e (extend_fit h),e⟩

end Witt

end

end TruthMines.SevenMonodromy
