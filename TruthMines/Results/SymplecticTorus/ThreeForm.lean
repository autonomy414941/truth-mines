module

public import TruthMines.Results.SymplecticTorus.Cubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

structure ThreeForm (A : Action G V Λ) (w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  ne : w ≠ 0
  skew : ∀ u v z, w u v z = -w v u z
  cyc : ∀ u v z, w u v z = w v z u
  inv : ∀ g u v z, w (A.ρ g u) (A.ρ g v) (A.ρ g z) = w u v z

variable {w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {d : ℝ}

lemma ThreeForm.diag (hw : A.ThreeForm w) (x z : V) : w x x z = 0 := by
  linarith [hw.skew x x z]

lemma ThreeForm.plane (hw : A.ThreeForm w) (hg : A.Scale g d) (hx : x ∈ A.normal g)
    (hz : z ∈ A.normal g) : w x (A.ρ g x) z = 0 := by
  obtain ⟨u,rfl⟩ := hz
  have he := hw.inv g x (A.ρ g x) u
  rw [hg.sq hx, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hw.diag,
    smul_zero, zero_sub, hw.skew (A.ρ g x) x, neg_neg] at he
  rw [move_apply, map_sub, he, sub_self]

private lemma quadratic_pair {a b r s d : ℝ} (h : 0 < d) (h' : d < 4)
    (ha : a ≠ 0) (h₁ : r*a + s*b = 0) (h₂ : r*b + s*((2-d)*b-a) = 0) :
    r = 0 ∧ s = 0 := by
  have he : (r^2 + (2-d)*r*s + s^2) * a = 0 := by
    linear_combination (r + (2-d)*s) * h₁ - s * h₂
  have h₃ := (mul_eq_zero.mp he).resolve_right ha
  have h₄ : d*(r-s)^2 + (4-d)*(r+s)^2 = 0 := by linear_combination 4*h₃
  have he₁ := mul_nonneg h.le (sq_nonneg (r-s))
  have he₂ := mul_nonneg (sub_nonneg.mpr h'.le) (sq_nonneg (r+s))
  have h₅ : (r-s)^2 = 0 := (mul_eq_zero.mp (show d*(r-s)^2 = 0 by linarith)).resolve_left h.ne'
  have h₆ : (r+s)^2 = 0 :=
    (mul_eq_zero.mp (show (4-d)*(r+s)^2 = 0 by linarith)).resolve_left (sub_pos.mpr h').ne'
  constructor <;> linarith [sq_eq_zero_iff.mp h₅, sq_eq_zero_iff.mp h₆]

private lemma Scale.pair_coeff (hg : A.Scale g d) (h : d < 4)
    (hx : x ∈ A.normal g) (hy : y ∈ A.normal g)
    (p : V →ₗ[ℝ] ℝ) (hx' : p x ≠ 0) (hy' : p y = 0) (hgy : p (A.ρ g y) = 0)
    {r s m n : ℝ}
    (he : r • x + s • A.ρ g x + m • y + n • A.ρ g y = 0) : r = 0 ∧ s = 0 := by
  have e := congrArg p he
  have e' := congrArg p (congrArg (A.ρ g) he)
  simp only [map_add, map_smul, smul_eq_mul, hy', hgy, mul_zero, add_zero, map_zero] at e
  simp only [map_add, map_smul, hg.sq hx, hg.sq hy, map_sub, hy', hgy,
    smul_eq_mul, mul_zero, sub_zero, add_zero, map_zero] at e'
  exact quadratic_pair hg.pos h hx' e e'

variable [FiniteDimensional ℝ V]

/-- On a four-dimensional real normal the alternating cube has no invariant
vectors. For a non-involutive rotation, a nonzero evaluation would give a
basis in two invariant planes, on both of which contraction vanishes. -/
lemma ThreeForm.line_lt (hw : A.ThreeForm w) (hg : A.Scale g d) (h : d < 4)
    (hx : x ∈ A.normal g) (hy : y ∈ A.normal g) (hz : z ∈ A.normal g) :
    w x y z = 0 := by
  by_contra hn
  let v : Fin 4 → V := ![x, A.ρ g x, y, A.ρ g y]
  have hv : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro l he
    rw [Fin.sum_univ_four] at he
    change l 0 • x + l 1 • A.ρ g x + l 2 • y + l 3 • A.ρ g y = 0 at he
    have h₁ := hg.pair_coeff h hx hy ((w.flip y).flip z) hn (hw.diag y z)
      (by change w (A.ρ g y) y z = 0; rw [hw.skew, hw.plane hg hy hz, neg_zero]) he
    have he' : l 2 • y + l 3 • A.ρ g y + l 0 • x + l 1 • A.ρ g x = 0 := by
      convert he using 1; abel
    have h₂ := hg.pair_coeff h hy hx ((w x).flip z) hn (hw.diag x z) (hw.plane hg hx hz) he'
    intro i
    fin_cases i <;> first | exact h₁.1 | exact h₁.2 | exact h₂.1 | exact h₂.2
  have hspan : Submodule.span ℝ (Set.range v) = A.normal g := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i <;> first | exact hx | exact hy | exact rho_self_mem hx | exact rho_self_mem hy
    · rw [finrank_span_eq_card hv, Fintype.card_fin, hg.mirror.dim]
  have hker : A.normal g ≤ LinearMap.ker (w x y) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change w x y (v i) = 0
    fin_cases i
    · change w x y x = 0
      rw [← hw.cyc,hw.diag]
    · change w x y (A.ρ g x) = 0
      rw [hw.skew, hw.cyc,hw.plane hg hx hy,neg_zero]
    · change w x y y = 0
      rw [hw.cyc,hw.diag]
    · change w x y (A.ρ g y) = 0
      rw [hw.cyc,hw.plane hg hy hx]
  exact hn (hker hz)

lemma ThreeForm.line [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hw : A.ThreeForm w) (hg : A.Mirror g)
    (hx : x ∈ A.normal g) (hy : y ∈ A.normal g) (hz : z ∈ A.normal g) :
    w x y z = 0 := by
  rcases hg.scale_cases with h | h | h | h
  · exact hw.line_lt h (by norm_num) hx hy hz
  · exact hw.line_lt h (by norm_num) hx hy hz
  · exact hw.line_lt h (by norm_num) hx hy hz
  have he := hw.inv g x y z
  simp only [h.minus hx, h.minus hy, h.minus hz, map_neg, LinearMap.neg_apply, neg_neg] at he
  linarith

/-- If no two entries from one reflection line are detected, invariance forces
every contraction against the line to be zero. Translate the line to finish. -/
lemma ThreeForm.some_pair (hw : A.ThreeForm w) (hg : A.Mirror g) :
    ∃ x ∈ A.normal g, ∃ y ∈ A.normal g, w x y ≠ 0 := by
  by_contra! h
  have vanish (u : V) (hu : u ∈ A.normal g) (v z : V) : w u v z = 0 := by
    have eq (a : V) (ha : a ∈ A.normal g) : w a v z = w a (A.ρ g v) (A.ρ g z) := by
      have h₁ := h a ha _ (A.move_mem g v)
      rw [move_apply, map_sub, sub_eq_zero] at h₁
      have h₂ : w a (A.ρ g v) (A.move g z) = 0 := by
        rw [hw.skew,hw.cyc,h a ha _ (A.move_mem g z),LinearMap.zero_apply,neg_zero]
      rw [move_apply, map_sub, sub_eq_zero] at h₂
      rw [h₁,h₂]
    obtain ⟨p,rfl⟩ := hu
    rw [← move_proj A g p, move_apply, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      eq _ (rho_self_mem (A.proj_mem g p)), hw.inv, sub_self]
  apply hw.ne
  ext u v z
  change w u v z = 0
  refine hg.on_orbit (P := fun a => w a v z = 0) ?_ (by simp) ?_ u
  · intro k a ha
    rw [normal_conj] at ha
    obtain ⟨b,hb,rfl⟩ := ha
    change w (A.ρ k b) v z = 0
    simpa only [rho_apply_inv,vanish b hb] using hw.inv k b (A.ρ k⁻¹ v) (A.ρ k⁻¹ z)
  · intro a b ha hb
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,ha,hb,add_zero]

lemma ThreeForm.pair_test [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hw : A.ThreeForm w) (hg : A.Mirror g)
    (hx : x ∈ A.normal g) (hy : y ∈ A.normal g) (hn : w x y ≠ 0) :
    A.Test g (w x y) := by
  refine ⟨hg, hn, fun _ hz => hw.line hg hx hy hz, ?_, ?_⟩
  · rintro k _ hp _ ⟨u,rfl⟩
    have hs (v : V) (hv : v ∈ A.normal g) : A.ρ k v = v :=
      mem_perp_iff.mp ((Submodule.mem_orthogonal _ _).mpr fun b hb =>
        (Submodule.mem_orthogonal' _ _).mp (hp hb) v hv)
    have e := hw.inv k x y u
    rw [hs x hx, hs y hy] at e
    rw [move_apply,map_sub,e,sub_self]
  · intro k _ _ he v
    have h := hw.inv k x y v
    simp only [he _ hx, he _ hy, map_neg, LinearMap.neg_apply, neg_neg] at h
    exact h

lemma ThreeForm.test [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hw : A.ThreeForm w) (hg : A.Mirror g) : ∃ f, A.Test g f := by
  obtain ⟨x,hx,y,hy,hn⟩ := hw.some_pair hg
  exact ⟨_, hw.pair_test hg hx hy hn⟩

end TruthMines.Results.SymplecticTorus.Action
