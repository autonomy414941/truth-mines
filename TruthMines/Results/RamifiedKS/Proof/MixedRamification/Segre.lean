module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.DescentCoordinates
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.GraphGeneration
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Reproduction
public import Mathlib.Tactic.LinearCombination

/-!
# The addition graph is algebraic cut out in three blocks
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

open Graph MvPolynomial

variable {I A : Type} [Fintype I] [AddCommGroup A] {n : ℕ}

def cube (u : Points ((I ⊕ I) ⊕ I)) (i : I × I × I) : ℂ :=
  left (left u) i.1 * right (left u) i.2.1 * right u i.2.2

omit [Fintype I] in
theorem subs_cube : Substitution (cube (I := I)) := by
  intro i
  refine ⟨X (.inl (.inl i.1)) * X (.inl (.inr i.2.1)) * X (.inr i.2.2),fun x => ?_⟩
  rw [map_mul,map_mul,eval_X,eval_X,eval_X]
  rfl

omit [Fintype I] in
theorem proportional {x y : Points I} (hx : x ≠ 0) {a b : ℂ} (ha : a ≠ 0)
    (he : ∀ i, x i * a = b * y i) : ∃ r : ℂ, r ≠ 0 ∧ x = r • y := by
  have e : x = (b/a) • y := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff ha,he]
  exact ⟨_,fun h => hx (by rw [e,h,zero_smul]),e⟩

omit [Fintype I] in
theorem unscale {x y z X₀ Y₀ Z₀ : Points I} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    {c : ℂ} (h : ∀ i j k, x i * y j * z k = c * (X₀ i * Y₀ j * Z₀ k)) :
    (∃ r : ℂ, r ≠ 0 ∧ x = r • X₀) ∧ (∃ r : ℂ, r ≠ 0 ∧ y = r • Y₀) ∧
    ∃ r : ℂ, r ≠ 0 ∧ z = r • Z₀ := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! e;exact hx (funext e)
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by by_contra! e;exact hy (funext e)
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by by_contra! e;exact hz (funext e)
  refine ⟨proportional hx (b := c * Y₀ j * Z₀ k) (mul_ne_zero hj hk) (fun l => ?_),
    proportional hy (b := c * X₀ i * Z₀ k) (mul_ne_zero hi hk) (fun l => ?_),
    proportional hz (b := c * X₀ i * Y₀ j) (mul_ne_zero hi hj) (fun l => ?_)⟩
  · linear_combination h l j k
  · linear_combination h i l k
  · linear_combination h i j l

variable {P : I → V → ℂ} {π₀ : V →+ A} {Q : Coordinates I A}

omit [NormedSpace ℂ V] in
theorem Models.add_cone (h : Models P π₀ Q) (hs : Function.Surjective π₀) :
    addCone Q = cube ⁻¹' coneOf (segre P) := by
  ext u
  have hz : (0 : Points (I × I × I)) ∈ coneOf (segre P) := ⟨0,0,zero_smul _ _⟩
  constructor
  · change u ∈ addCone Q → cube u ∈ coneOf (segre P)
    rintro (e|e|e|⟨a,b,ha,hb,hc⟩)
    · rwa [show cube u = 0 by funext i; simp [cube,e]]
    · rwa [show cube u = 0 by funext i; simp [cube,e]]
    · rwa [show cube u = 0 by funext i; simp [cube,e]]
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    rw [← map_add] at hc
    obtain ⟨r,_,er⟩ := h.reverse x ha
    obtain ⟨s,_,es⟩ := h.reverse y hb
    obtain ⟨t,_,et⟩ := h.reverse (x+y) hc
    refine ⟨(x,y),r*s*t,?_⟩
    funext i
    simp only [cube,er,es,et,Pi.smul_apply,smul_eq_mul,coord,segre,tensor3]
    ring
  · rintro ⟨⟨x,y⟩,c,e⟩
    by_cases hx : left (left u) = 0
    · exact Or.inl hx
    by_cases hy : right (left u) = 0
    · exact Or.inr (Or.inl hy)
    by_cases hz : right u = 0
    · exact Or.inr (Or.inr (Or.inl hz))
    obtain ⟨⟨r,hr,er⟩,⟨s,hs,es⟩,⟨t,ht,et⟩⟩ :=
      unscale (X₀ := coord P x) (Y₀ := coord P y) (Z₀ := coord P (x+y))
        hx hy hz (c := c) (fun i j k => congrFun e.symm (i,j,k))
    refine Or.inr (Or.inr (Or.inr ⟨π₀ x,π₀ y,?_,?_,?_⟩))
    · rw [er];exact (h x).smul hr
    · rw [es];exact (h y).smul hs
    · rw [et,← map_add];exact (h _).smul ht

variable [FiniteDimensional ℂ V] [DiscreteTopology L] {H}

theorem Models.group (h : Models P π₀ Q) (hP : Full H n P) (hn : Large H n)
    (ht : Large (triple H) n) (hπ : QuotientMap L π₀) (hL : Covered L) :
    ProjectiveGroup Q := by
  have := discrete_pair L
  refine ⟨h.inj hP hn hπ hL,?_,?_⟩
  · rw [h.cone hπ.surj]
    exact hP.closed hL hn
  · rw [h.add_cone hπ.surj]
    exact ((hP.segre_full hL hn).closed hL.pair ht).preimage subs_cube

end Theta

end

end TruthMines.MixedRamification
