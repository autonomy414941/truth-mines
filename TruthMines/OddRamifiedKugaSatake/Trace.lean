module

public import TruthMines.OddRamifiedKugaSatake.Lift
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Trace along both projections of the marked correspondence

The geometric fibre is enumerated by the two roots of the base equation.
The sum is over *all* incident pairs of coordinates in the algebraically
closed overfield. The equalities of forms therefore do not depend on a
choice of sheet or a choice of sign of a square root.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

variable {K : Type*} [Field K]

/-- Regularity at a point on the base of the projection in the second variable. -/
structure Good (s a k x : K) : Prop where
  lead : leading s a k x ≠ 0
  simple : ∀ z : K, roof s a k x z = 0 → Simple s a k x z

theorem Simple.swap {s a k x z : K} (r : Simple s a k x z) :
    Simple s a (-k) z x := by
  refine ⟨(roof_swap _ _ _ _ _).trans r.base, ?_, r.dx⟩
  rw [neg_neg]
  exact r.dz

theorem weights_add {s a k x z z' : K} (hz : roof s a k x z = 0)
    (hz' : roof s a k x z' = 0) (hd : z ≠ z') (hn : slope s a k x z ≠ 0) :
    numerator s a k x z / slope s a k x z +
      numerator s a k x z' / slope s a k x z' = 1 := by
  have h : leading s a k x * (z + z') + middle s a k x = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    rw [roof_expand] at hz hz'
    linear_combination hz - hz'
  have he : slope s a k x z' = -slope s a k x z := by
    unfold slope
    linear_combination 2 * h
  rw [he, div_neg, ← sub_eq_add_neg, ← sub_div, div_eq_iff hn]
  unfold numerator slope
  linear_combination -h

variable [IsAlgClosed K] [CharZero K]

theorem Good.two {s a k x : K} (g : Good s a k x) :
    ∃ z z' : K, z ≠ z' ∧ ∀ t : K, roof s a k x t = 0 ↔ t = z ∨ t = z' := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq
    (discrim (leading s a k x) (middle s a k x) (trailing s a k x)) zero_lt_two
  let z := (-middle s a k x + d) / (2 * leading s a k x)
  let z' := (-middle s a k x - d) / (2 * leading s a k x)
  have roots : ∀ t : K, roof s a k x t = 0 ↔ t = z ∨ t = z' := by
    intro t
    rw [roof_expand, sq]
    exact quadratic_eq_zero_iff g.lead (by rw [← hd, sq]) t
  refine ⟨z, z', ?_, roots⟩
  have hn := (g.simple z ((roots z).mpr (.inl rfl))).dz
  intro e
  apply hn
  have hm : 2 * leading s a k x ≠ 0 := mul_ne_zero two_ne_zero g.lead
  have h₁ : (2 * leading s a k x) * z = -middle s a k x + d := mul_div_cancel₀ _ hm
  have h₂ : (2 * leading s a k x) * z = -middle s a k x - d := by
    rw [e]
    exact mul_div_cancel₀ _ hm
  unfold slope
  linear_combination h₁ / 2 + h₂ / 2

omit [Field K] [IsAlgClosed K] [CharZero K] in
private theorem pair_sum {M : Type*} [AddCommMonoid M] (f : K × K → M)
    (p : K × K → Prop) (z z' v v' : K) (m : M)
    (hz : z ≠ z') (hp : ∀ t w : K, p (t, w) ↔ (t = z ∧ w = v) ∨ (t = z' ∧ w = v'))
    (he : f (z, v) + f (z', v') = m) :
    ∃ S : Finset (K × K), (∀ t w : K, (t, w) ∈ S ↔ p (t, w)) ∧
      S.card = 2 ∧ ∑ q ∈ S, f q = m := by
  classical
  have hd : (z, v) ≠ (z', v') := fun h => hz (congrArg Prod.fst h)
  refine ⟨{(z, v), (z', v')}, ?_, by simp [hd], ?_⟩
  · intro t w
    simp only [hp, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  · simpa [hd] using he

variable {B : Type*} [Field B] [Algebra B K] {s t a u k x y z v : K}

/-- Trace from the octic to the sextic in the exterior algebra at the two
geometric points of the fibre. -/
theorem trace_octic (hs : s ^ 2 = 2) (ha : a ≠ 0) (g : Good s a k x)
    (ds : wedgeBase B t s = 0) (da : wedgeBase B t a = 0) (dk : wedgeBase B t k = 0)
    (hy : y ^ 2 = sextic a u k x) (hy₀ : y ≠ 0) :
    ∃ S : Finset (K × K), (∀ z v : K, (z, v) ∈ S ↔ Incidence s a u k x y z v) ∧
      S.card = 2 ∧ ∑ q ∈ S, adjointForm B t a q.1 q.2 = planeForm B t x y := by
  obtain ⟨z, z', hd, h⟩ := g.two
  have p := (h z).mpr (.inl rfl)
  have p' := (h z').mpr (.inr rfl)
  let r (w : K) := -a * y * slope s a (-k) w x / numerator s a k x w
  have lift (w : K) (hw : roof s a k x w = 0) :
      adjointForm B t a w (r w) = (numerator s a k x w / slope s a k x w) •
        planeForm B t x y := by
    have e := g.simple w hw
    have i := (e.lift_right hs u y (r w) hy).mpr rfl
    exact pullback_octic _ _ _ _ _ _ _ _ ds da dk hw hy₀ ((e.nonzero hs ha i).mp hy₀)
      e.dz i.lift
  refine pair_sum (fun q => adjointForm B t a q.1 q.2)
    (fun q => Incidence s a u k x y q.1 q.2) z z' (r z) (r z') _ hd ?_ ?_
  · intro w b
    change Incidence s a u k x y w b ↔ _
    constructor
    · intro i
      have eq := ((g.simple w i.base).lift_right hs _ _ _ hy).mp i
      rcases (h w).mp i.base with rfl | rfl
      · exact .inl ⟨rfl, eq⟩
      · exact .inr ⟨rfl, eq⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ((g.simple _ p).lift_right hs _ _ _ hy).mpr rfl
      · exact ((g.simple _ p').lift_right hs _ _ _ hy).mpr rfl
  · change adjointForm B t a z (r z) + adjointForm B t a z' (r z') = _
    rw [lift z p, lift z' p', ← add_smul, weights_add p p' hd (g.simple _ p).dz, one_smul]

/-- The transpose trace on the sextic form has the real quadratic multiplier
`2 - s` on the octic form. -/
theorem trace_sextic (hs : s ^ 2 = 2) (ha : a ≠ 0) (g : Good s a (-k) z)
    (ds : wedgeBase B t s = 0) (da : wedgeBase B t a = 0) (dk : wedgeBase B t k = 0)
    (hv : v ^ 2 = (2 - s) * octic a u k z) (hv₀ : v ≠ 0) :
    ∃ S : Finset (K × K), (∀ x y : K, (x, y) ∈ S ↔ Incidence s a u k x y z v) ∧
      S.card = 2 ∧ ∑ q ∈ S, planeForm B t q.1 q.2 = (2 - s) • adjointForm B t a z v := by
  obtain ⟨x, x', hd, h⟩ := g.two
  have p := (h x).mpr (.inl rfl)
  have p' := (h x').mpr (.inr rfl)
  let r (w : K) := v * numerator s a k w z / (-a * slope s a (-k) z w)
  have simple (w : K) (hw : roof s a (-k) z w = 0) : Simple s a k w z := by
    simpa only [neg_neg] using (g.simple w hw).swap
  have lift (w : K) (hw : roof s a (-k) z w = 0) :
      planeForm B t w (r w) = (2 - s) • (numerator s a (-k) z w / slope s a (-k) z w) •
        adjointForm B t a z v := by
    have e := simple w hw
    have i := (e.lift_left hs ha u (r w) v hv).mpr rfl
    exact pullback_sextic _ _ _ _ _ _ _ _ ds da dk e.base ((e.nonzero hs ha i).mpr hv₀) hv₀
      e.dx (e.converse hs i)
  refine pair_sum (fun q => planeForm B t q.1 q.2)
    (fun q => Incidence s a u k q.1 q.2 z v) x x' (r x) (r x') _ hd ?_ ?_
  · intro w b
    change Incidence s a u k w b z v ↔ _
    constructor
    · intro i
      have hw := (roof_swap s a k w z).trans i.base
      have eq := ((simple w hw).lift_left hs ha _ _ _ hv).mp i
      rcases (h w).mp hw with rfl | rfl
      · exact .inl ⟨rfl, eq⟩
      · exact .inr ⟨rfl, eq⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ((simple _ p).lift_left hs ha _ _ _ hv).mpr rfl
      · exact ((simple _ p').lift_left hs ha _ _ _ hv).mpr rfl
  · change planeForm B t x (r x) + planeForm B t x' (r x') = _
    rw [lift x p, lift x' p', ← smul_add, ← add_smul, weights_add p p' hd (g.simple _ p).dz,
      one_smul]

end TruthMines.OddRamifiedKugaSatake
