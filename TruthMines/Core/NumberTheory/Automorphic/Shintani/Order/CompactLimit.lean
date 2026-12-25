/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.ClassMatch

/-!
# CompactLimit

Recovery of conjugators and norm representatives from all levels by compactness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

section CompactOrderNormProfile

/-! Twisted conjugacy of compact integral unit groups is detected by
their finite congruence profiles; compatible profiles have representatives. -/


open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {Q : ℕ → Type*} [∀ n, Group (Q n)] [∀ n, TopologicalSpace (Q n)] [∀ n, T2Space (Q n)]

/-- The actual class maps of a system of congruence quotient maps. -/
def twistCongruenceProfile (F : MulAut G) (Fq : ∀ n, MulAut (Q n))
    (r : ∀ n, G →* Q n) (hr : ∀ n x, r n (F x) = Fq n (r n x)) (d : ℕ)
    (x : Quotient (twistedSetoid F d)) (n : ℕ) :
    Quotient (twistedSetoid (Fq n) d) :=
  twistedClassMap F (Fq n) (r n) (hr n) d x

omit [TopologicalSpace G] [CompactSpace G] [∀ n, TopologicalSpace (Q n)] [∀ n, T2Space (Q n)] in
private theorem twistPeriod_all (F : MulAut G) (d : ℕ) (hF : F ^ d = 1) (x : G) :
    x ∈ fixedGroup (F ^ d) := by
  change (F ^ d) x = x
  rw [hF]
  rfl

/-- Congruence detection of ordinary or twisted conjugacy for a
compact group. The quotient system is required to separate points. -/
theorem twistCongruenceProfile_injective [IsTopologicalGroup G]
    (F : MulAut G) (Fq : ∀ n, MulAut (Q n)) (d : ℕ) (hF : F ^ d = 1) (hFc : Continuous F)
    (r : ∀ n, G →* Q n) (hr : ∀ n x, r n (F x) = Fq n (r n x))
    (hcont : ∀ n, Continuous (r n)) (hsurj : ∀ n, Function.Surjective (r n))
    (hsep : ∀ x y, (∀ n, r n x = r n y) → x = y)
    (hmono : ∀ {m n}, m ≤ n → ∀ x y, r n x = r n y → r m x = r m y) :
    Function.Injective (twistCongruenceProfile F Fq r hr d) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro x y hxy
  let C : ℕ → Set G := fun n => {u | r n (u⁻¹ * x.val * F u) = r n y.val}
  have hCc (n : ℕ) : IsClosed (C n) :=
    isClosed_eq ((hcont n).comp ((continuous_inv.mul continuous_const).mul hFc)) continuous_const
  have hCn (n : ℕ) : (C n).Nonempty := by
    have h := congrFun hxy n
    change Quotient.mk _ (twistedFixedMap F (Fq n) (r n) (hr n) d x) =
      Quotient.mk _ (twistedFixedMap F (Fq n) (r n) (hr n) d y) at h
    obtain ⟨a,ha⟩ := (Quotient.exact h : (twistedSetoid (Fq n) d).r _ _)
    obtain ⟨u,hu⟩ := hsurj n a.val
    refine ⟨u,?_⟩
    change r n (u⁻¹ * x.val * F u) = r n y.val
    simp only [map_mul, map_inv, hr, hu]
    exact ha
  have hCm : ∀ m n, m ≤ n → C n ⊆ C m := fun m n h u hu => hmono h _ _ hu
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n => hCm n (n + 1) (Nat.le_succ n)) hCn (hCc 0).isCompact hCc
  exact Quotient.sound ⟨⟨u, twistPeriod_all F d hF u⟩, hsep _ _ (Set.mem_iInter.mp hu)⟩

variable [∀ n, Finite (Q n)]

/-- Every compatible sequence of finite twisted classes comes from
an actual integral unit. Only compactness, not convergence of an
arbitrary sequence of selected representatives, is needed. -/
theorem twistCongruenceProfile_exists
    (F : MulAut G) (Fq : ∀ n, MulAut (Q n)) (d : ℕ) (hF : F ^ d = 1)
    (r : ∀ n, G →* Q n) (hr : ∀ n x, r n (F x) = Fq n (r n x))
    (hcont : ∀ n, Continuous (r n)) (hsurj : ∀ n, Function.Surjective (r n))
    (c : ∀ n, Quotient (twistedSetoid (Fq n) d))
    (hcompatible : ∀ {m n}, m ≤ n → ∀ x : fixedGroup (F ^ d),
      Quotient.mk _ (twistedFixedMap F (Fq n) (r n) (hr n) d x) = c n →
      Quotient.mk _ (twistedFixedMap F (Fq m) (r m) (hr m) d x) = c m) :
    ∃ x, twistCongruenceProfile F Fq r hr d x = c := by
  let lift (u : G) : fixedGroup (F ^ d) := ⟨u,twistPeriod_all F d hF u⟩
  let A (n : ℕ) : Set (Q n) := {w | ∃ a : fixedGroup (Fq n ^ d), a.val = w ∧ Quotient.mk _ a = c n}
  let C (n : ℕ) : Set G := (r n) ⁻¹' A n
  have hCc (n : ℕ) : IsClosed (C n) := (Set.toFinite (A n)).isClosed.preimage (hcont n)
  have hC (n : ℕ) (u : G) : u ∈ C n ↔ Quotient.mk _ (twistedFixedMap F (Fq n) (r n) (hr n) d (lift u)) = c n := by
    change (∃ a : fixedGroup (Fq n ^ d), a.val = r n u ∧ Quotient.mk _ a = c n) ↔ _
    constructor
    · rintro ⟨a,ha,hc⟩
      have he : a = twistedFixedMap F (Fq n) (r n) (hr n) d (lift u) := Subtype.ext ha
      rwa [he] at hc
    · intro hu
      exact ⟨_,rfl,hu⟩
  have hCn (n : ℕ) : (C n).Nonempty := by
    obtain ⟨a,ha⟩ := Quotient.exists_rep (c n)
    obtain ⟨u,hu⟩ := hsurj n a.val
    exact ⟨u,a,hu.symm,ha⟩
  have hCm : ∀ m n, m ≤ n → C n ⊆ C m := fun m n h u hu =>
    (hC m u).mpr (hcompatible h (lift u) ((hC n u).mp hu))
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n => hCm n (n + 1) (Nat.le_succ n)) hCn (hCc 0).isCompact hCc
  refine ⟨Quotient.mk _ (lift u),funext fun n => ?_⟩
  exact (hC n u).mp (Set.mem_iInter.mp hu n)

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end CompactOrderNormProfile

section CompactOrdinaryAndNormLimit

/-! Ordinary conjugacy profiles and inverse-limit comparison of
compatible finite norm equivalences. -/


open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {G H J : Type*} [Group G] [Group H] [Group J]

private def orderAllPoint (x : G) : fixedGroup ((1 : MulAut G) ^ (0 : ℕ)) := ⟨x,rfl⟩

/-- The identity-twisted profile is the ordinary conjugacy profile. -/
private def ordinaryTwistClassEquiv :
    Quotient (twistedSetoid (1 : MulAut G) 0) ≃ ConjClasses G where
  toFun := Quotient.lift (fun x => ConjClasses.mk x.val) fun x y h => by
    obtain ⟨a,ha⟩ := h
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    apply isConj_iff.mpr
    refine ⟨a.val⁻¹,?_⟩
    change a.val⁻¹ * x.val * a.val = y.val at ha
    simpa only [inv_inv] using ha
  invFun := Quotient.lift (fun x => Quotient.mk _ (orderAllPoint x)) fun x y h => by
    obtain ⟨a,ha⟩ := isConj_iff.mp h
    refine Quotient.sound ⟨orderAllPoint a⁻¹, ?_⟩
    change (a⁻¹)⁻¹ * x * a⁻¹ = y
    simpa only [inv_inv] using ha
  left_inv := fun x => Quotient.inductionOn x (fun _ => rfl)
  right_inv := fun x => Quotient.inductionOn x (fun _ => rfl)

private theorem ordinaryTwistClassEquiv_map (r : G →* H)
    (x : Quotient (twistedSetoid (1 : MulAut G) 0)) :
    ordinaryTwistClassEquiv (twistedClassMap 1 1 r (fun _ => rfl) 0 x) =
      ConjClasses.map r (ordinaryTwistClassEquiv x) :=
  Quotient.inductionOn x (fun _ => rfl)

/-- Factorization on genuine twisted class maps is just factorization
of the equivariant maps on units. -/
theorem twistClassMap_factor (F : MulAut G) (F' : MulAut H) (F'' : MulAut J) (d : ℕ)
    (r : G →* H) (s : H →* J) (t : G →* J)
    (hr : ∀ x, r (F x) = F' (r x)) (hs : ∀ x, s (F' x) = F'' (s x))
    (ht : ∀ x, t (F x) = F'' (t x)) (hf : ∀ x, s (r x) = t x)
    (z : Quotient (twistedSetoid F d)) :
    twistedClassMap F' F'' s hs d (twistedClassMap F F' r hr d z) =
      twistedClassMap F F'' t ht d z := by
  refine Quotient.inductionOn z fun x => ?_
  change Quotient.mk _ (twistedFixedMap F' F'' s hs d (twistedFixedMap F F' r hr d x)) =
    Quotient.mk _ (twistedFixedMap F F'' t ht d x)
  congr 1
  exact Subtype.ext (hf x.val)

theorem ordinaryClassMap_factor (r : G →* H) (s : H →* J) (t : G →* J)
    (hf : ∀ x, s (r x) = t x) (z : ConjClasses G) :
    ConjClasses.map s (ConjClasses.map r z) = ConjClasses.map t z := by
  obtain ⟨x,rfl⟩ := z.exists_rep
  exact congrArg ConjClasses.mk (hf x)

variable [TopologicalSpace G] [CompactSpace G] {Q : ℕ → Type*}
  [∀ n, Group (Q n)] [∀ n, TopologicalSpace (Q n)] [∀ n, T2Space (Q n)]

theorem ordinaryCongruenceProfile_injective [IsTopologicalGroup G]
    (r : ∀ n, G →* Q n) (hcont : ∀ n, Continuous (r n)) (hsurj : ∀ n, Function.Surjective (r n))
    (hsep : ∀ x y, (∀ n, r n x = r n y) → x = y)
    (hmono : ∀ {m n}, m ≤ n → ∀ x y, r n x = r n y → r m x = r m y) :
    Function.Injective (fun (x : ConjClasses G) n => ConjClasses.map (r n) x) := by
  let E := ordinaryTwistClassEquiv (G := G)
  have hi := twistCongruenceProfile_injective (G := G) (Q := Q) 1 (fun _ => 1) 0 (by simp)
    continuous_id r (fun _ _ => rfl) hcont hsurj hsep (fun h a b => hmono h a b)
  intro x y h
  apply E.symm.injective
  apply hi
  funext n
  apply (ordinaryTwistClassEquiv (G := Q n)).injective
  change ordinaryTwistClassEquiv (twistedClassMap 1 1 (r n) (fun _ => rfl) 0 (E.symm x)) =
    ordinaryTwistClassEquiv (twistedClassMap 1 1 (r n) (fun _ => rfl) 0 (E.symm y))
  rw [ordinaryTwistClassEquiv_map, ordinaryTwistClassEquiv_map]
  change ConjClasses.map (r n) (E (E.symm x)) = ConjClasses.map (r n) (E (E.symm y))
  simpa only [E.apply_symm_apply] using congrFun h n

variable [∀ n, Finite (Q n)]

theorem ordinaryCongruenceProfile_exists
    (r : ∀ n, G →* Q n) (hcont : ∀ n, Continuous (r n)) (hsurj : ∀ n, Function.Surjective (r n))
    (c : ∀ n, ConjClasses (Q n))
    (hcompatible : ∀ {m n}, m ≤ n → ∀ x : ConjClasses G,
      ConjClasses.map (r n) x = c n → ConjClasses.map (r m) x = c m) :
    ∃ x : ConjClasses G, ∀ n, ConjClasses.map (r n) x = c n := by
  let E (n : ℕ) := ordinaryTwistClassEquiv (G := Q n)
  let c' n := (E n).symm (c n)
  obtain ⟨x,hx⟩ := twistCongruenceProfile_exists (G := G) (Q := Q)
    1 (fun _ => 1) 0 (by simp) r (fun _ _ => rfl) hcont hsurj c' (by
      intro m n h z hz
      apply (E m).injective
      change ConjClasses.map (r m) (ConjClasses.mk z.val) = E m (c' m)
      rw [(E m).apply_symm_apply]
      apply hcompatible h
      have hz' := congrArg (E n) hz
      change ConjClasses.map (r n) (ConjClasses.mk z.val) = E n (c' n) at hz'
      simpa only [c', (E n).apply_symm_apply] using hz')
  refine ⟨ordinaryTwistClassEquiv x,fun n => ?_⟩
  have hh := congrArg (E n) (congrFun hx n)
  change ordinaryTwistClassEquiv (twistedClassMap 1 1 (r n) (fun _ => rfl) 0 x) = E n (c' n) at hh
  rw [ordinaryTwistClassEquiv_map] at hh
  simpa only [c', (E n).apply_symm_apply] using hh

/-- Compatible finite equivalences induce the unique equivalence of
the separated profiles when each required compatible family lifts. -/
theorem equivalence_of_norm_profiles
    {U V : Type*} {A B : ℕ → Type*}
    (p : U → ∀ n, A n) (q : V → ∀ n, B n)
    (hp : Function.Injective p) (hq : Function.Injective q) (e : ∀ n, A n ≃ B n)
    (hf : ∀ u, ∃ v, ∀ n, q v n = e n (p u n))
    (hg : ∀ v, ∃ u, ∀ n, p u n = (e n).symm (q v n)) :
    ∃ f : U ≃ V, ∀ u n, q (f u) n = e n (p u n) := by
  let f (u : U) := (hf u).choose
  have hf' (u : U) (n : ℕ) : q (f u) n = e n (p u n) := (hf u).choose_spec n
  have hinj : Function.Injective f := by
    intro a b hab
    apply hp
    funext n
    apply (e n).injective
    rw [← hf' a n, ← hf' b n, hab]
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨u,hu⟩ := hg v
    refine ⟨u,hq (funext fun n => ?_)⟩
    rw [hf' u n, hu n, (e n).apply_symm_apply]
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,hf'⟩

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end CompactOrdinaryAndNormLimit
