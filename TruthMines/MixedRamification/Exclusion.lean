module

public import TruthMines.MixedRamification.Witt
public import TruthMines.MixedRamification.Embedding
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Separation from the eight-dimensional quadratic locus

No linear map with nonzero multiplier exists even locally on the
two obstructed sides. The comparison lattice embeds over the rationals.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open Matrix
open scoped Matrix

namespace Witt

/-- A realization in the ambient space, allowing arbitrary similarities. -/
def Fits (K : Type) [Field K] (q : Sq 6) : Prop :=
  ∃ (f : (Fin 6 → K) →ₗ[K] (Fin 8 → K)) (r : K), r ≠ 0 ∧
    ∀ x, form K ambient (f x) = r * form K q x

theorem local_exclusion {K : Type} [Field K] [CharZero K] {b c : ℤ}
    (ha : AnisotropicMiddle K b c) {r s : K} (hrs : r^2 + s^2 = -1)
    {q : Sq 6} (e : Nonempty ((form K (normal b c)).IsometryEquiv (form K q))) :
    ¬ Fits K q := by
  obtain ⟨i⟩ := e
  rintro ⟨f,m,hm,h⟩
  let g : (Fin 8 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun x => ![x 0 - x 2, x 1 - x 3, x 4 - (r*x 6 - s*x 7), x 5 - (s*x 6 + r*x 7)]
      map_add' := by intro x y; funext j; fin_cases j <;> simp <;> ring
      map_smul' := by intro a x; funext j; fin_cases j <;> simp <;> ring }
  have isotropic (v : Fin 8 → K) (hv : g v = 0) : form K ambient v = 0 := by
    have h₀ : v 0 = v 2 := sub_eq_zero.mp (congrFun hv 0)
    have h₁ : v 1 = v 3 := sub_eq_zero.mp (congrFun hv 1)
    have h₄ : v 4 = r*v 6 - s*v 7 := sub_eq_zero.mp (congrFun hv 2)
    have h₅ : v 5 = s*v 6 + r*v 7 := sub_eq_zero.mp (congrFun hv 3)
    rw [ambient_apply,h₀,h₁,h₄,h₅]
    linear_combination -(v 6^2 + v 7^2)*hrs
  apply no_plane ha (g.comp (f.comp i.toLinearEquiv.toLinearMap))
  intro x hx
  have he := isotropic (f (i x)) hx
  rw [h, i.map_app] at he
  exact (mul_eq_zero.mp he).resolve_left hm

variable (p : ℕ) [Fact p.Prime]

def padic {n : ℕ} (x : Fin n → ℚ) : Fin n → ℚ_[p] := fun i => (x i : ℚ_[p])

theorem extend_fit {q : Sq 6} (h : Fits ℚ q) : Fits ℚ_[p] q := by
  obtain ⟨f,c,hc,hf⟩ := h
  let M := LinearMap.toMatrix' f
  let F := (M.map (Rat.castHom ℚ_[p])).mulVecLin
  have he (x) : F (padic p x) = padic p (f x) := by
    change M.map (Rat.castHom ℚ_[p]) *ᵥ padic p x = padic p (f x)
    rw [← LinearMap.toMatrix'_mulVec f x]
    funext i
    simp [mulVec, dotProduct, M, padic]
  have hd : DenseRange (padic p (n := 6)) :=
    DenseRange.piMap (f := fun _ : Fin 6 => (Rat.cast : ℚ → ℚ_[p])) (fun _ => Padic.denseRange_ratCast p)
  have eq (x : Fin 6 → ℚ) : form ℚ_[p] q (padic p x) = ((form ℚ q x : ℚ) : ℚ_[p]) := by
    simp [form_apply, dotProduct, mulVec, scalar_apply, padic]
  refine ⟨F, c, by exact_mod_cast hc, fun x => ?_⟩
  apply hd.induction_on x (p := fun v => form ℚ_[p] ambient (F v) = (c : ℚ_[p]) * form ℚ_[p] q v)
  · apply isClosed_eq
    · have hcF := F.continuous_of_finiteDimensional
      simp only [form_apply, mulVec, dotProduct]
      fun_prop
    · simp only [form_apply, mulVec, dotProduct]
      fun_prop
  · intro v
    rw [he, eq, ← Rat.cast_mul, ← hf]
    simp [form_apply, dotProduct, mulVec, scalar_apply, padic]

theorem outside_source : ¬Fits ℚ source ∧ ¬Fits ℚ_[3] source := by
  obtain ⟨t,ht⟩ := Local.minus_two
  have h : ¬Fits ℚ_[3] source :=
    local_exclusion middle_source (show t^2 + 1^2 = -1 by rw [ht]; norm_num) (source_normal _)
  exact ⟨fun e => h (extend_fit 3 e), h⟩

theorem outside_twist : ¬Fits ℚ twist ∧ ¬Fits ℚ_[5] twist := by
  obtain ⟨t,ht⟩ := Local.minus_one
  have h : ¬Fits ℚ_[5] twist :=
    local_exclusion middle_twist (show t^2 + 0^2 = -1 by rw [ht]; norm_num) (twist_normal _)
  exact ⟨fun e => h (extend_fit 5 e), h⟩

theorem Fits.unscale {K : Type} [Field K] [CharZero K] {q : Sq 6}
    {m : ℤ} (h : Fits K (m • q)) (hm : m ≠ 0) : Fits K q := by
  obtain ⟨f,r,hr,he⟩ := h
  refine ⟨f,r * (m:K),mul_ne_zero hr (Int.cast_ne_zero.mpr hm),fun x => ?_⟩
  rw [he, form_scale, mul_assoc]

end Witt

end

end TruthMines.MixedRamification
