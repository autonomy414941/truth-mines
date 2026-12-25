/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveFlagPush
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveFlagMoments

/-! # Graded operators of the standard relative projective flag -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
namespace StandardFlag
universe u

/-- Homogeneous coordinates, with the newest coordinate cutting out
the preceding projective space as its zero locus. -/
def Index : ℕ → Type u
  | 0 => PUnit
  | n+1 => Option (Index n)

instance indexFintype : (n : ℕ) → Fintype (Index.{u} n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => letI := indexFintype n; inferInstanceAs (Fintype (Option (Index n)))

instance indexNonempty : (n : ℕ) → Nonempty (Index.{u} n)
  | 0 => ⟨PUnit.unit⟩
  | _+1 => ⟨none⟩

instance indexZeroUnique : Unique (Index.{u} 0) := inferInstanceAs (Unique PUnit)
instance indexDecEq (n : ℕ) : DecidableEq (Index.{u} n) := Classical.decEq _

theorem card_index (n : ℕ) : Fintype.card (Index.{u} n) = n+1 := by
  induction n with
  | zero => exact Fintype.card_unique
  | succ n ih => change Fintype.card (Option (Index n)) = n+1+1; rw [Fintype.card_option,ih]

variable (k : Type u) [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
  [AlgebraicGeometry.IsNoetherian X]
local instance noethStandardFlag (I : Type u) [Fintype I] :
    AlgebraicGeometry.IsNoetherian (over I k s) := noetherianOverField (overProjection I k s ≫ s)

abbrev Base (p : ℤ) := ChowGroup (.ofField s) p
abbrev Group (n : ℕ) (p : ℤ) := ChowGroup (.ofField (baseStructure (Index n) k s)) p

/-- The flat pull with independently specified indices. -/
def flatAt (n : ℕ) (q p : ℤ) (h : p = q+n) : Base k s q →+ Group k s n p :=
  fieldFlatChowPull (overProjection (Index n) k s) s _ rfl (overPureDimension (Index n) k s)
    q p (by simpa only [card_index,Nat.add_sub_cancel] using h)

/-- Degree coordinates of the flat pull on a family of homogeneous classes. -/
def flat (n : ℕ) : (∀ p, Base k s p) →+ (∀ p, Group k s n p) where
  toFun a p := flatAt k s n (p-n) p (by omega) (a (p-n))
  map_zero' := by funext p; exact map_zero _
  map_add' a b := by funext p; exact map_add _ _ _

theorem flat_apply (n : ℕ) (a : ∀ p, Base k s p) (p q : ℤ) (e : p = q+n) :
    flat k s n a p = flatAt k s n q p e (a q) := by
  have e' : q = p-n := by omega
  subst q; rfl

/-- The closed hyperplane push, grade by grade. -/
def closed (n : ℕ) : (∀ p, Group k s n p) →+ (∀ p, Group k s (n+1) p) where
  toFun a p := hyperplanePush (Index n) k s p (a p)
  map_zero' := by funext p; exact map_zero _
  map_add' a b := by funext p; exact map_add _ _ _

/-- Positive hyperplane operator; degree decreases by one. -/
def cap [IsSeparated s] (n : ℕ) : (∀ p, Group k s n p) →+ (∀ p, Group k s n p) where
  toFun a p := separatedChowCap (baseStructure (Index n) k s) p (relativeTwist_rankOne (Index n) k s) (a (p+1))
  map_zero' := by funext p; exact map_zero _
  map_add' a b := by funext p; exact map_add _ _ _

/-- The structural proper push, grade by grade. -/
def push (n : ℕ) : (∀ p, Group k s n p) →+ (∀ p, Base k s p) where
  toFun a p := ChowPush.properChowPush (overProjection (Index n) k s) s p (a p)
  map_zero' := by funext p; exact map_zero _
  map_add' a b := by funext p; exact map_add _ _ _

theorem push_closed (n : ℕ) (x) : push k s (n+1) (closed k s n x) = push k s n x := by
  funext p; exact push_hyperplanePush (Index n) k s p _

theorem cap_closed [IsSeparated s] (n : ℕ) (x) : cap k s (n+1) (closed k s n x) = closed k s n (cap k s n x) := by
  funext p; exact cap_hyperplanePush (Index n) k s p _

theorem push_flat_zero (x) : push k s 0 (flat k s 0 x) = x := by
  funext p
  change ChowPush.properChowPush _ s p (flat k s 0 x p) = x p
  rw [flat_apply k s 0 x p p (by simp)]
  exact push_pull_of_iso _ s _ (x p)

theorem push_flat_succ (n : ℕ) (x) : push k s (n+1) (flat k s (n+1) x) = 0 := by
  funext p
  let π := overProjection (Index (n+1)) k s
  let r := Fintype.card (Index.{u} (n+1))-1
  have hr : r = n+1 := by simp [r,card_index]
  obtain ⟨q,hq⟩ : ∃ q : ℤ, p = q+r := ⟨p-r,by omega⟩
  subst p
  change ChowPush.properChowPush π s (q+r) (flat k s (n+1) x (q+r)) = 0
  rw [flat_apply k s (n+1) x _ q (by rw [hr])]
  exact push_pull_of_positive_dimension π s (overPureDimension _ k s) (by omega) q (x q)

theorem cap_flat [IsSeparated s] (n : ℕ) (x) :
    cap k s (n+1) (flat k s (n+1) x) = closed k s n (flat k s n x) := by
  funext p
  let q := p-(n : ℤ)
  change separatedChowCap (baseStructure (Option (Index n)) k s) p _
    (flat k s (n+1) x (p+1)) = hyperplanePush (Index n) k s p (flat k s n x p)
  rw [flat_apply k s (n+1) x (p+1) q (by dsimp [q]; omega),flat_apply k s n x p q (by dsimp [q]; omega)]
  exact cap_projective_pull (Index n) k s q p (by rw [card_index]; dsimp [q]; omega) (x q)

end StandardFlag
end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
