module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.BlockValues
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Ramification

/-!
# Local Clifford model for an auxiliary obstruction prime

For 2/11 and the signed discriminant square locally, the last
binary block is hyperbolic. The first two give the quaternion
norm form on the remaining four coordinates.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

def coeff (h : ℕ) : ℤ := -627*(h : ℤ)

variable {K : Type} [Field K] [CharZero K]

def diagMap (s : K) (u v : K) : (Fin 6 → K) →ₗ[K] (Fin 6 → K) where
  toFun x := ![(u*(x 4 - s*x 5) + v*x 5 + (x 4 - s*x 5) - v/u*x 5)/2,
    x 0 - 4*x 1, x 1, (x 2 - 4*x 3)/3, x 3/3,
    (u*(x 4 - s*x 5) + v*x 5 - (x 4 - s*x 5) + v/u*x 5)/2]
  map_add' := by intro x y; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intro t x; funext i; fin_cases i <;> simp <;> ring

private theorem diff_injective {s u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    Function.Injective (diagMap s u v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h₀ := congrFun hx 0
  have h₁ := congrFun hx 1
  have h₂ := congrFun hx 2
  have h₃ := congrFun hx 3
  have h₄ := congrFun hx 4
  have h₅ := congrFun hx 5
  let U := x 4 - s*x 5
  change (u*U+v*x 5+U-v/u*x 5)/2 = 0 at h₀
  change (u*U+v*x 5-U+v/u*x 5)/2 = 0 at h₅
  have hA : u*U+v*x 5 = 0 := by linear_combination h₀ + h₅
  have hB : U-v/u*x 5 = 0 := by linear_combination h₀ - h₅
  have hd : x 5 = 0 := by
    field_simp at hB
    apply mul_left_cancel₀ hv
    rw [mul_zero]
    grind
  have hc : x 4 = 0 := by simpa [U,hd] using hB
  simp [diagMap] at h₁ h₂ h₃ h₄
  funext i
  fin_cases i <;> simp [hd,hc,h₂,h₄] <;> grind

def scaleMap (r : K) : (Fin 6 → K) →ₗ[K] (Fin 6 → K) where
  toFun x := ![x 0,x 1,r*x 2,x 3,r*x 4,x 5]
  map_add' := by intro x y; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intro t x; funext i; fin_cases i <;> simp <;> ring

omit [CharZero K] in
private theorem scale_injective {r : K} (hr : r ≠ 0) : Function.Injective (scaleMap r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h := fun i => congrFun hx i
  funext i
  fin_cases i
  · simpa [scaleMap] using h 0
  · simpa [scaleMap] using h 1
  · simpa [scaleMap,hr] using h 2
  · simpa [scaleMap] using h 3
  · simpa [scaleMap,hr] using h 4
  · simpa [scaleMap] using h 5

private theorem split_last (k : ℕ) {w : K} (hw : w^2 = -95 * (factor k : K))
    (x : Fin 6 → K) :
    let y := diagMap ((b k : K) / a k) ((a k : K) / 48) (44*w/48) x
    (-48) * (y 0 ^ 2 - y 5 ^ 2) =
      -(a k : K)*x 4^2 + 2*(b k : K)*x 4*x 5 - 5*(a k : K)*x 5^2 := by
  have ha : (a k : K) ≠ 0 := Int.cast_ne_zero.mpr (by unfold a; positivity)
  have e : 5*(a k : K)^2 - (b k : K)^2 = 183920*(factor k : K) := by
    exact_mod_cast first_factor k
  simp [diagMap]
  field_simp
  grind

private theorem to_normal (h k : ℕ) (r w : K) (hr : 2*r^2 = 11)
    (hw : w^2 = -95*(factor k : K)) (x : Fin 6 → K) :
    let y := scaleMap r (diagMap ((b k : K) / a k) ((a k : K) / 48) (44*w/48) x)
    form K ((-48 : ℤ) • normal (coeff h) (2*coeff h)) y = form K (Q h k) x := by
  let z := diagMap ((b k : K) / a k) ((a k : K) / 48) (44*w/48) x
  have e : -48*(z 0^2-z 5^2) = -(a k : K)*x 4^2 + 2*(b k : K)*x 4*x 5 - 5*(a k : K)*x 5^2 := split_last k hw x
  change form K ((-48 : ℤ) • normal (coeff h) (2*coeff h)) (scaleMap r z) = _
  rw [form_scale,normal,form_diagonal,source_apply]
  have h₁ : z 1 = x 0 - 4*x 1 := rfl
  have h₂ : z 2 = x 1 := rfl
  have h₃ : z 3 = (x 2 - 4*x 3)/3 := rfl
  have h₄ : z 4 = x 3/3 := rfl
  norm_num [scaleMap,h₁,h₂,h₃,h₄,Fin.sum_univ_succ,coeff,headForm]
  grind

theorem pencil_normal (h k : ℕ) {r w : K} (hr : 2*r^2 = 11)
    (hw : w^2 = -95*(factor k : K)) :
    Nonempty ((form K (Q h k)).IsometryEquiv
      (form K ((-48 : ℤ) • normal (coeff h) (2*coeff h)))) := by
  have hr' : r ≠ 0 := by intro e; rw [e] at hr; norm_num at hr
  have hw' : w ≠ 0 := by
    intro e
    have ht : (factor k : K) ≠ 0 := Nat.cast_ne_zero.mpr (factor_pos k).ne'
    rw [e] at hw
    exact (mul_ne_zero (by norm_num : (-95 : K) ≠ 0) ht) (by simpa using hw.symm)
  have ha : (a k : K) ≠ 0 := Int.cast_ne_zero.mpr (by unfold a; positivity)
  let L := scaleMap r ∘ₗ diagMap ((b k : K) / a k) ((a k : K) / 48) (44*w/48)
  have hi : Function.Injective L := (scale_injective hr').comp
    (diff_injective (div_ne_zero ha (by norm_num))
      (div_ne_zero (mul_ne_zero (by norm_num) hw') (by norm_num)))
  exact ⟨⟨LinearEquiv.ofBijective L
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩,
    to_normal h k r w hr hw⟩⟩

end Pencil

end Bend

end

end TruthMines.ElevenTwist
