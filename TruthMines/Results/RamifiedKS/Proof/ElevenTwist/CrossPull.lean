module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Cross

/-!
# Transport with two denominator factors

For the transpose map on the second factor, the action on
endomorphisms is precomposition. No surface class changes.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology

variable {T X : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace X] [ChartedSpace T X] [IsManifold 𝓘(ℝ, T) ∞ X] [FiniteDimensional ℝ T]
variable {U A : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace A] [ChartedSpace U A] [IsManifold 𝓘(ℝ, U) ∞ A] [FiniteDimensional ℝ U]
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace B] [ChartedSpace V B] [IsManifold 𝓘(ℝ, V) ∞ B] [FiniteDimensional ℝ V]
variable {H H' : Type} [AddCommGroup H] [Module ℚ H] [AddCommGroup H'] [Module ℚ H']
  {I J S : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
variable {W C : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace C] [ChartedSpace W C] [IsManifold 𝓘(ℝ, W) ∞ C] [FiniteDimensional ℝ W]
variable {Y D : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace D] [ChartedSpace Y D] [IsManifold 𝓘(ℝ, Y) ∞ D] [FiniteDimensional ℝ Y]

open Module
attribute [local instance] closedGroup

variable {f : A → C} {g : B → D}
  (hf : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, W) ∞ f) (hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Y) ∞ g)
  {a : H →ₗ[ℚ] DR W C 1} {b : Dual ℚ H →ₗ[ℚ] DR Y D 1}
  {a' : H' →ₗ[ℚ] DR U A 1} {b' : Dual ℚ H' →ₗ[ℚ] DR V B 1}
  {p : H →ₗ[ℚ] H'} {q : H' →ₗ[ℚ] H} {r s : ℚ}


private theorem samePair {P Q R H G : Type} [AddCommGroup P] [Module ℚ P]
    [AddCommGroup Q] [Module ℚ Q] [AddCommGroup R] [Module ℚ R]
    [AddCommGroup H] [Module ℚ H] [AddCommGroup G] [Module ℚ G]
    (b : P →ₗ[ℚ] Q →ₗ[ℚ] R) (u : H →ₗ[ℚ] P) (v : G →ₗ[ℚ] Q)
    (x : H) (y : G) (r s : ℚ) {w : R} {a : P} {c : Q}
    (hw : w = b a c) (ha : a = u (r • x)) (hc : c = v (s • y)) :
    w = (r*s) • b (u x) (v y) := by
  rw [hw,ha,hc,map_smul,map_smul,map_smul,LinearMap.smul_apply,map_smul,mul_smul]

theorem onCohom_cross (ha : ∀ x, drPull hf 1 (a x) = a' (r • p x))
    (hb : ∀ y, drPull hg 1 (b y) = b' (s • q.dualMap y))
    (x : H) (y : Dual ℚ H) :
    onCohom (T := T) (X := X) hf hg 2 (cross (T := T) (X := X) a b x y) =
      (r*s) • cross (T := T) (X := X) a' b' (p x) (q.dualMap y) := by
  let i := fromLeft (T := T) (X := X) (U := U) (A := A) (V := V) (B := B) 1
  let j := fromRight (T := T) (X := X) (U := U) (A := A) (V := V) (B := B) 1
  let k := fromLeft (T := T) (X := X) (U := W) (A := C) (V := Y) (B := D) 1
  let l := fromRight (T := T) (X := X) (U := W) (A := C) (V := Y) (B := D) 1
  have hl := (onCohom_left (T := T) (X := X) hf hg (a x)).trans (congrArg i (ha x))
  have hr := (onCohom_right (T := T) (X := X) hf hg (b y)).trans (congrArg j (hb y))
  exact samePair (cup (E := T × U × V) (M := X × A × B) 1 1)
    (i ∘ₗ a') (j ∘ₗ b') (p x) (q.dualMap y) r s
    (onCohom_cup hf hg (k (a x)) (l (b y))) hl hr

set_option maxHeartbeats 430000 in
theorem onCohom_component (ha : ∀ x, drPull hf 1 (a x) = a' (r • p x))
    (hb : ∀ y, drPull hg 1 (b y) = b' (s • q.dualMap y))
    (e : Basis I ℚ H) (e' : Basis J ℚ H') (β : DR T X 2) (u : End ℚ H) :
    onCohom (T := T) (X := X) hf hg 4 (component e a b β u) =
      (r*s) • component e' a' b' β (p ∘ₗ u ∘ₗ q) := by
  have h := contract_map e e' (cross (T := T) (X := X) a b) (cross (T := T) (X := X) a' b') p q
    (onCohom (T := T) (X := X) hf hg 2) (r*s) (onCohom_cross (T := T) (X := X) hf hg ha hb) u
  change onCohom (T := T) (X := X) hf hg (2+2)
    (cup (E := T × W × Y) (M := X × C × D) 2 2 (fromBase (U := W) (V := Y) (A := C) (B := D) 2 β) (contract e (cross (T := T) (X := X) a b) u)) = _
  rw [onCohom_cup, onCohom_base, h, map_smul]
  rfl

set_option maxHeartbeats 430000 in
theorem onCohom_full (ha : ∀ x, drPull hf 1 (a x) = a' (r • p x))
    (hb : ∀ y, drPull hg 1 (b y) = b' (s • q.dualMap y))
    (e : Basis I ℚ H) (e' : Basis J ℚ H') (β : S → DR T X 2) (u : S → End ℚ H) :
    onCohom (T := T) (X := X) hf hg 4 (fullClass e a b β u) =
      (r*s) • fullClass e' a' b' β (fun j => p ∘ₗ u j ∘ₗ q) := by
  rw [fullClass, fullClass, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => onCohom_component hf hg ha hb e e' (β j) (u j)

end

end TruthMines.ElevenTwist
