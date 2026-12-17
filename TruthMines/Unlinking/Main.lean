module

public import TruthMines.Unlinking.Sharing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Gaussian polynomial unlinking in dimension three

For arbitrary degrees, two independent homogeneous real polynomials
of a standard three-dimensional Gaussian depend, in some orthogonal
coordinates, on disjoint coordinate blocks.

* `unlink_nonconstant` gives the intrinsic line versus plane statement.
* `homogeneous_unlinking` includes constants and supplies an actual
  linear isometric equivalence and complementary sets of coordinates. -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Unlinking


variable {f g : V → ℝ} {d e : ℕ} {v u w : V} {p q : Poly}

/-- Unlinking in the pointwise sense, on the whole vector space. -/
def Unlinked (f g : V → ℝ) : Prop :=
  ∃ (T : V ≃ₗᵢ[ℝ] V) (S : Set (Fin 3)),
    (∀ x y : V, (∀ i ∈ S, x i = y i) → f (T x) = f (T y)) ∧
    (∀ x y : V, (∀ i ∈ Sᶜ, x i = y i) → g (T x) = g (T y))

theorem Unlinked.symm (h : Unlinked f g) : Unlinked g f := by
  obtain ⟨T, S, hf, hg⟩ := h
  exact ⟨T, Sᶜ, hg, by simpa using hf⟩

theorem Frame.blocks (h : Frame v u w) (hf : OnLine f v) (hg : Ignores g v) :
    Unlinked f g := by
  refine ⟨h.isom, {1}, ?_, ?_⟩
  · intro x y he
    rw [hf (h.isom x), hf (h.isom y)]
    change f (⟪v, coords v u w x⟫ • v) = f (⟪v, coords v u w y⟫ • v)
    simp [coords, inner_add_right, real_inner_smul_right,
      h.vu, h.vw, h.nv, he 1 rfl]
  · intro x y he
    change g (coords v u w x) = g (coords v u w y)
    rw [coords, coords, hg, hg, he 0 (by decide), he 2 (by decide)]

theorem unlink_forms (hf : Form f d) (hg : Form g e) (hi : IndepFun f g μ) :
    Unlinked f g ∧ ∃ a : V, ‖a‖ = 1 ∧
      ((OnLine f a ∧ Ignores g a) ∨ (OnLine g a ∧ Ignores f a)) := by
  obtain ⟨v, hv⟩ := hf.peak
  obtain ⟨u, hu⟩ := hg.peak
  have iv := extreme hf hg hv hi
  have iu := extreme hg hf hu hi.symm
  obtain ⟨w, hw⟩ := extend_pair hv.unit hu.unit (peak_orthogonal hu hg.pos hv.unit iv)
  have fb := toBinary hf hv hw.nw hw.vw
  have gb := toBinary hg hu hw.nw hw.uw
  rcases cannot_share fb gb (hw.independent hf hg iu iv hi) with hs | hs
  · have hh := hw.onLine iu hs
    exact ⟨hw.blocks hh iv, v, hv.unit, .inl ⟨hh, iv⟩⟩
  · have hh := hw.swap.onLine iv hs
    exact ⟨(hw.swap.blocks hh iu).symm, u, hu.unit, .inr ⟨hh, iu⟩⟩

theorem unlink_nonconstant (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous e)
    (hd : 0 < d) (he : 0 < e) (hp' : p ≠ 0) (hq' : q ≠ 0)
    (hi : IndepFun (value p) (value q) (stdGaussian V)) :
    ∃ a : V, ‖a‖ = 1 ∧
      ((OnLine (value p) a ∧ Ignores (value q) a) ∨
       (OnLine (value q) a ∧ Ignores (value p) a)) :=
  (unlink_forms (form_value hp hd hp') (form_value hq he hq') hi).2

private theorem constant_case (hp : p.IsHomogeneous d) (h : ¬ (0 < d ∧ p ≠ 0)) :
    Unlinked (value p) g := by
  refine ⟨LinearIsometryEquiv.refl ℝ V, ∅, ?_, ?_⟩
  · intro x y _
    by_cases hz : p = 0
    · simp [value, hz]
    have hd : d = 0 := Nat.eq_zero_of_not_pos fun h' => h ⟨h', hz⟩
    subst d
    have hc (z : V) : value p 0 = value p z := by simpa using (homogeneous_pieces hp).2.1 0 z
    exact (hc _).symm.trans (hc _)
  · intro x y he
    have hxy : x = y := by ext i; exact he i (by simp)
    rw [hxy]

/-- The homogeneous U-conjecture in three dimensions. -/
theorem homogeneous_unlinking (p q : MvPolynomial (Fin 3) ℝ)
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous e)
    (hi : IndepFun (value p) (value q) (stdGaussian (EuclideanSpace ℝ (Fin 3)))) :
    Unlinked (value p) (value q) := by
  by_cases hp' : 0 < d ∧ p ≠ 0
  · by_cases hq' : 0 < e ∧ q ≠ 0
    · exact (unlink_forms (form_value hp hp'.1 hp'.2) (form_value hq hq'.1 hq'.2) hi).1
    · exact (constant_case hq hq').symm
  · exact constant_case hp hp'

end TruthMines.Unlinking
