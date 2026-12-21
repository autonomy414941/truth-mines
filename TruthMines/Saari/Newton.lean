module

public import TruthMines.Saari.Directions
public import TruthMines.Saari.Mass

/-!
# Projecting the Newtonian equations

Positions and velocities are planar, encoded by complex numbers.
The finite index type labels the bodies. Each unordered interaction
appears twice in the projection, with half the weight on each order.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Saari

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Newton's law in units where the gravitational constant is one. -/
def newton (m : B → ℝ) (p a : B → ℂ) : Prop :=
  ∀ i, a i = ∑ j ∈ univ.erase i,
    (m j : ℂ) * (p j - p i) / (↑‖p j - p i‖ : ℂ)^3

/-- A collision-free solution with center of mass at zero, on an open interval. -/
structure Solution (m : B → ℝ) (s : Set ℝ) (q v a : ℝ → B → ℂ) : Prop where
  positive : ∀ i, 0 < m i
  domain : IsOpen s
  interval : Convex ℝ s
  position : ∀ t ∈ s, ∀ i, HasDerivAt (fun r => q r i) (v t i) t
  velocity : ∀ t ∈ s, ∀ i, HasDerivAt (fun r => v r i) (a t i) t
  centered : ∀ t ∈ s, ∑ i, (m i : ℂ) * q t i = 0
  regular : ∀ t ∈ s, Function.Injective (q t)
  equation : ∀ t ∈ s, newton m (q t) (a t)

private def term (m : B → ℝ) (p w : B → ℂ) (i j : B) : ℂ :=
  (m i : ℂ) * m j * ir (p i - p j)^3 * (p i - p j) * conj (w i)

variable {m : B → ℝ} {p a : B → ℂ}

private lemma test_newton (h : newton m p a) (w : B → ℂ) :
    mass m w a = -(∑ i, ∑ j, term m p w i j) := by
  unfold mass
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [h i,← add_sum_erase _ (term m p w i) (mem_univ i),
    show term m p w i i = 0 from by simp [term],zero_add,← sum_neg_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [term,ir,norm_sub_rev (p j) (p i),div_eq_mul_inv,inv_pow]
  ring

private abbrev Edge (B : Type*) := {b : B × B // b.1 ≠ b.2}

private def direction (e f : B → ℂ) (b : Edge B) : Plane :=
  (e b.val.1 - e b.val.2, f b.val.1 - f b.val.2)

private def weight (m : B → ℝ) (b : Edge B) : ℝ := m b.val.1 * m b.val.2 / 2

omit [Fintype B] [DecidableEq B] in
private lemma direction_eval (e f : B → ℂ) (b : Edge B) (x : Plane) :
    ev (direction e f b) x = place e f x b.val.1 - place e f x b.val.2 := by
  dsimp [ev,direction,place]
  ring

private lemma symmetrize (m : B → ℝ) (e f : B → ℂ) (x w : Plane) :
    forceSum (direction e f) (weight m) x w =
      ∑ i, ∑ j, term m (place e f x) (place e f w) i j := by
  let T := term m (place e f x) (place e f w)
  let A (b : B × B) := (T b.1 b.2 + T b.2 b.1) / 2
  calc
    _ = ∑ b : Edge B, A b.val := by
      unfold forceSum
      apply sum_congr rfl
      rintro ⟨⟨i,j⟩,_⟩ _
      rw [direction_eval,direction_eval]
      dsimp only [A,T,term,weight]
      rw [show ir (place e f x j - place e f x i) =
          ir (place e f x i - place e f x j) by unfold ir; rw [norm_sub_rev],
        map_sub,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
    _ = ∑ b, A b := by
      rw [← sum_subtype (univ.filter (fun b : B × B => b.1 ≠ b.2))
        (fun b => by simp) A]
      apply sum_filter_of_ne
      rintro ⟨i,j⟩ _ hn
      intro he
      change i = j at he
      subst j
      simp [A,T,term] at hn
    _ = _ := by
      rw [Fintype.sum_prod_type]
      dsimp only [A]
      simp_rw [← Finset.sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i j => T j i)]
      change _ = ∑ i, ∑ j, T i j
      ring

private lemma projected {e f : B → ℂ} {x : Plane} (h : newton m p a)
    (hx : place e f x = p) (w : Plane) :
    ip w (coord m e f a) = -forceSum (direction e f) (weight m) x w := by
  rw [← mass_place,test_newton h,symmetrize,hx]

variable {s : Set ℝ} {q v a₀ : ℝ → B → ℂ}

/-- For span of dimension at most two, constant polar inertia forces
constant complex momentum and all distances constant. -/
theorem Solution.invariants [Nontrivial B] (h : Solution m s q v a₀)
    (hI : ∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r))
    (hrank : Module.finrank ℂ (Submodule.span ℂ (q '' s)) ≤ 2)
    {t r : ℝ} (ht : t ∈ s) (hr : r ∈ s) :
    mass m (q t) (v t) = mass m (q r) (v r) ∧
      ∀ i j, ‖q t i - q t j‖ = ‖q r i - q r j‖ := by
  have hn : q t ≠ 0 := by
    obtain ⟨i,j,hij⟩ := exists_pair_ne B
    exact fun hz => hij (h.regular t ht (by rw [hz]; rfl))
  obtain ⟨e,f,he⟩ := modes h.positive h.centered hrank ht hn
  have hm (b : Edge B) : 0 < weight m b :=
    div_pos (mul_pos (h.positive _) (h.positive _)) (by norm_num)
  have hc := measured_invariants hm h.domain h.interval
    (x := fun z => coord m e f (q z)) (u := fun z => coord m e f (v z))
    (a := fun z => coord m e f (a₀ z))
    (l := direction e f) (fun z hz => coord_deriv (h.position z hz) e f m)
    (fun z hz => coord_deriv (h.velocity z hz) e f m)
    (by
      intro z hz b
      rw [direction_eval,he z hz]
      exact sub_ne_zero.mpr (fun hh => b.prop (h.regular z hz hh)))
    (fun z hz => projected (h.equation z hz) (he z hz))
    (by
      intro z hz y hy
      rw [← mass_place,← mass_place,he z hz,he y hy,mass_self,mass_self,hI z hz y hy])
    ht hr
  obtain ⟨hp,hl⟩ := hc
  rw [← mass_place,← mass_place,he t ht,he r hr] at hp
  refine ⟨hp,fun i j => ?_⟩
  by_cases hij : i = j
  · simp [hij]
  have H := hl ⟨(i,j),hij⟩
  rw [direction_eval,direction_eval,he t ht,he r hr] at H
  exact H

end TruthMines.Saari
