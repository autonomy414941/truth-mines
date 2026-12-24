module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.UnitLift
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Discriminants

/-!
# Returning to the initial section at the split prime

Three unit square roots account for the change of first coefficient,
the change of binary determinant and the rescaled middle binary form.
The comparison uses the original inclusion, without a classification
of quadratic forms over a local field.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

private def toInitial : Rect 6 6 := Entries.read 6 6
  [[0, 10, -28, -130, 9, 25],
   [2, 0, -26, -28, 5, 9],
   [-1, -5, 15, -5, -7, 5],
   [-1, -1, -1, 15, 1, -7],
   [-1, 5, 7, 5, -4, 10],
   [1, -1, 1, 7, 2, -4]]

variable {K : Type} [Field K] [CharZero K]

theorem at_origin :
    Nonempty ((form K (Q 1 0)).IsometryEquiv (form K resonant)) := by
  have e : toInitialᵀ * resonant * toInitial = (2 : ℤ)^2 • Q 1 0 := by
    apply Entries.ext
    rw [product_eval,product_eval]
    decide +kernel
  apply isometry K (by norm_num : (2 : ℤ) ≠ 0) e
  change ((Int.castRingHom K).mapMatrix (Q 1 0)).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr (det_ne 1 0 (by decide))

def returnMap (k : ℕ) (u v w : K) : (Fin 6 → K) →ₗ[K] (Fin 6 → K) where
  toFun x := ![x 0,x 1,u*x 2,u*x 3,
    ((a k : K)*x 4 - (b k : K)*x 5 + 110*w*x 5)/(198*v),w*x 5/v]
  map_add' := by intro x y;funext i;fin_cases i <;> simp <;> ring
  map_smul' := by intro t x;funext i;fin_cases i <;> simp <;> ring

private theorem return_injective (k : ℕ) {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Function.Injective (returnMap k u v w) := by
  have ha : (a k : K) ≠ 0 := Int.cast_ne_zero.mpr (by unfold a; positivity)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have hz : x 5 = 0 := by simpa [returnMap,hw,hv] using congrFun hx 5
  funext i
  fin_cases i
  · exact congrFun hx 0
  · exact congrFun hx 1
  · simpa [returnMap,hu] using congrFun hx 2
  · simpa [returnMap,hu] using congrFun hx 3
  · simpa [returnMap,hz,ha,hv] using congrFun hx 4
  · exact hz

private theorem middle_return (h k : ℕ) {u v w : K} (hu : u^2 = h) (x : Fin 6 → K) :
    headForm K 1 (returnMap k u v w x) = headForm K h x := by
  simp [headForm,returnMap]
  grind

private theorem last_return (k : ℕ) {v w : K} (hv : (a k : K) = 198*v^2)
    (hw : w^2 = factor k) (s t : K) :
    let m := ((a k : K)*s - (b k : K)*t + 110*w*t)/(198*v)
    let n := w*t/v
    (-198)*m^2 + 220*m*n - 990*n^2 =
      -(a k : K)*s^2 + 2*(b k : K)*s*t - 5*(a k : K)*t^2 := by
  have ha : (a k : K) ≠ 0 := Int.cast_ne_zero.mpr (by unfold a; positivity)
  have h₀ : v ≠ 0 := by intro e;exact ha (by simp [hv,e])
  have he : 5*(a k : K)^2 - (b k : K)^2 = 183920*(factor k : K) := by exact_mod_cast first_factor k
  dsimp only
  field_simp
  grind

theorem return_isometry (h k : ℕ) {u v w : K} (hh : 0 < h)
    (hu : u^2 = h) (hv : (a k : K) = 198*v^2) (hw : w^2 = factor k) :
    Nonempty ((form K (Q h k)).IsometryEquiv (form K resonant)) := by
  have hu' : u ≠ 0 := by intro e;exact (Nat.cast_ne_zero (R := K)).mpr hh.ne' (by simp [← hu,e])
  have ha : (a k : K) ≠ 0 := Int.cast_ne_zero.mpr (by unfold a; positivity)
  have hv' : v ≠ 0 := by intro e;exact ha (by simp [hv,e])
  have hw' : w ≠ 0 := by
    intro e
    exact (Nat.cast_ne_zero (R := K)).mpr (factor_pos k).ne' (by simp [← hw,e])
  have hi := return_injective k hu' hv' hw'
  let L := LinearEquiv.ofBijective (returnMap k u v w)
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  obtain ⟨e⟩ := at_origin (K := K)
  refine ⟨QuadraticMap.IsometryEquiv.trans ⟨L,?_⟩ e⟩
  intro x
  change form K (Q 1 0) (returnMap k u v w x) = form K (Q h k) x
  rw [source_apply,source_apply,middle_return h k hu]
  have he := last_return k hv hw (x 4) (x 5)
  have ha₀ : (a 0 : K) = 198 := by norm_num [a]
  have hb₀ : (b 0 : K) = 110 := by norm_num [b]
  rw [ha₀,hb₀]
  simp [returnMap]
  linear_combination he

end Pencil

end Bend

end

end TruthMines.ElevenTwist
