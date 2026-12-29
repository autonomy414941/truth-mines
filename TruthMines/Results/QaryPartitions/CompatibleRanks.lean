-- SPDX-License-Identifier: Apache-2.0
-- The counting steps in joint_average and joint_place adapt the work of
-- Guillaume Baud and the Left to Solve contributors (2026). See
-- TruthMines/Results/HypercubePartitions/Templates.lean and LICENSE-APACHE.
-- This file couples the maps along all binary directions at each position.
module

public import TruthMines.Results.HypercubePartitions.Templates
public import Mathlib.Algebra.Field.ZMod

/-!
# Compatible additive directions in the simultaneous plane construction

The intermediate alphabet is a binary
vector space B. At each position i the lift must depend additively on
the change of symbol a in B. We show that these constraints preserve
the rank estimate when supports at a common head are disjoint even
after forgetting the directions.
-/

@[expose] public section

namespace TruthMines.Results.QaryPartitions

open TruthMines.Results.HypercubePartitions

open Finset Green40Record.RFSpread Green40Record.RFChar
open scoped Classical
noncomputable section

variable {B I K Y E : Type} [AddCommGroup B] [Module (ZMod 2) B]
  [Field K] [Algebra (ZMod 2) K] [Fintype Y] {j t : ℕ}

private theorem separate {a b : B} (ha : a ≠ 0) (hne : a ≠ b) :
    ∃ f : B →ₗ[ZMod 2] ZMod 2, f a = 1 ∧ f b = 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ha
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases two (f b) with h|h
  · exact ⟨f, hf, h⟩
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (sub_ne_zero.mpr hne)
  rw [map_sub] at hg
  refine ⟨g - (g b) • f, ?_, ?_⟩ <;> simp [hf,h,hg]

variable (head : E → Y) (slope : E → K) (s : E → Fin j ↪ I × B)

/-- At a given head no position is used twice, even across edges. -/
def Separated : Prop :=
  ∀ e f, head e = head f → ∀ a b, (s e a).1 = (s f b).1 → e = f ∧ a = b

omit [Fintype Y] in
private theorem selector (sep : Separated head s) (i : I) (a : B) (ha : a ≠ 0) (y : Y) :
    ∃ f : B →ₗ[ZMod 2] ZMod 2, f a = 1 ∧ ∀ e b, head e = y →
      (s e b).1 = i → (s e b).2 ≠ a → f (s e b).2 = 0 := by
  by_cases h : ∃ e b, head e = y ∧ (s e b).1 = i ∧ (s e b).2 ≠ a
  · obtain ⟨e,b,hy,hi,ne⟩ := h
    obtain ⟨f,hf,hg⟩ := separate ha ne.symm
    refine ⟨f,hf,fun v c ey ei _ => ?_⟩
    obtain ⟨rfl,rfl⟩ := sep v e (ey.trans hy.symm) c b (ei.trans hi.symm)
    exact hg
  · obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ha
    exact ⟨f,hf,fun e b hy hi ne => (h ⟨e,b,hy,hi,ne⟩).elim⟩

/-- Extend one prescribed linear map at a given direction to a full
additive family of linear maps, respecting all the other plane cuts. -/
theorem extend_direction (sep : Separated head s) (i : I) (a : B) (ha : a ≠ 0)
    (g : (Fin t → K) →ₗ[K] ↥(U head slope s (i,a))) :
    ∃ f : ∀ b : B, (Fin t → K) →ₗ[K] ↥(U head slope s (i,b)),
      f a = g ∧ ∀ b c x, (f (b+c) x).val = (f b x).val + (f c x).val := by
  choose L hL kill using selector head s sep i a ha
  obtain ⟨L₀,h₀⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ha
  let k := algebraMap (ZMod 2) K
  let z (x : Fin t → K) := (g x).val
  let h (b : B) : (Fin t → K) →ₗ[K] Ambient K Y j :=
    { toFun := fun x => (fun y => k (L y b) • (z x).1 y, k (L₀ b) • (z x).2)
      map_add' := by
        intro x y
        apply Prod.ext
        · funext v
          simp [z, smul_add]
        · simp [z, smul_add]
      map_smul' := by
        intro c x
        apply Prod.ext
        · funext v
          simp [z, smul_comm _ c]
        · simp [z, smul_comm _ c] }
  have eq (x) : h a x = (g x).val := by
    apply Prod.ext
    · funext y
      simp [h,hL,z]
    · simp [h,h₀,z]
  have ok (b : B) (x) : h b x ∈ U head slope s (i,b) := by
    by_cases hab : b = a
    · subst b
      rw [eq]
      exact (g x).property
    apply mem_U.mpr
    intro e u he
    have hz : L (head e) b = 0 := by
      have z' := kill (head e) e u rfl (congrArg Prod.fst he)
      simpa [he, hab] using z'
    apply mem_cut.mpr
    simp [h,hz]
  refine ⟨fun b => (h b).codRestrict _ (ok b), ?_, fun b c x => ?_⟩
  · exact LinearMap.ext (fun x => Subtype.ext (eq x))
  · simp only [LinearMap.codRestrict_apply]
    apply Prod.ext
    · funext y
      simp [h, add_smul]
    · simp [h, add_smul]

/-- The extra constraint needed for an alphabet whose elements are
binary vectors. The map in the direction argument must be additive. -/
def joint (t : ℕ) : AddSubgroup (RankTrial (U head slope s) t) where
  carrier := {f | ∀ i : I, ∀ b c : B, ∀ x,
    (f (i,b+c) x).val = (f (i,b) x).val + (f (i,c) x).val}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i b c x
    simp only [Pi.add_apply, LinearMap.add_apply, Submodule.coe_add]
    rw [hf i b c x, hg i b c x, add_add_add_comm]
  neg_mem' := by
    intro f hf i b c x
    simp only [Pi.neg_apply, LinearMap.neg_apply, Submodule.coe_neg]
    rw [hf i b c x, neg_add]

theorem extend_edge (sep : Separated head s) (nz : ∀ e a, (s e a).2 ≠ 0)
    (e : E) (g : RankTrial (U head slope s) t) :
    ∃ f : joint head slope s t, ∀ a, f.val (s e a) = g (s e a) := by
  have one (i : I) : ∃ f : ∀ b : B, (Fin t → K) →ₗ[K] ↥(U head slope s (i,b)),
      (∀ a, (s e a).1 = i → f (s e a).2 = g (i, (s e a).2)) ∧
      ∀ b c x, (f (b+c) x).val = (f b x).val + (f c x).val := by
    by_cases h : ∃ a, (s e a).1 = i
    · obtain ⟨a, ha⟩ := h
      obtain ⟨f, hf, add⟩ := extend_direction head slope s sep i (s e a).2 (nz e a)
        (g (i, (s e a).2))
      refine ⟨f, fun b hb => ?_, add⟩
      have eq := (sep e e rfl b a (hb.trans ha.symm)).2
      subst b
      exact hf
    · exact ⟨fun _ => 0, fun a ha => (h ⟨a, ha⟩).elim, by simp⟩
  choose f hits adds using one
  exact ⟨⟨fun p => f p.1 p.2, adds⟩, fun a => hits _ a rfl⟩

/-- An event depending on a surjective marginal has the same frequency
in a finite group and in a subgroup with the same marginal. -/
private theorem swap_frequency {G : Type} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype H] (bad : G → Prop)
    (proj : ∀ x : G, ∃ y : H, ∀ z, bad (z + x) ↔ bad (z + y.val)) :
    Fintype.card G * (univ.filter fun y : H => bad y.val).card =
      Fintype.card H * (univ.filter bad).card := by
  let f (z : G) : ℕ := if bad z then 1 else 0
  have left (x : G) : ∑ y : H, f (y.val + x) = ∑ y : H, f y.val := by
    obtain ⟨z,hz⟩ := proj x
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight z) (fun y : H => f y.val))
    exact sum_congr rfl fun y _ => if_congr (hz y.val) rfl rfl
  have right (y : H) : ∑ x : G, f (y.val + x) = ∑ x : G, f x :=
    Equiv.sum_comp (Equiv.addLeft y.val) f
  have sw : (∑ x : G, ∑ y : H, f (y.val + x)) = ∑ y : H, ∑ x : G, f (y.val + x) :=
    sum_comm
  simpa only [left, right, sum_const, card_univ, smul_eq_mul, f, ← card_filter] using sw

variable [Fintype B] [Fintype I] [Fintype K]

theorem joint_failure (sep : Separated head s) (nz : ∀ e a, (s e a).2 ≠ 0)
    (e : E) (t : ℕ) :
    Fintype.card (RankTrial (U head slope s) t) *
      (univ.filter fun f : joint head slope s t =>
        ¬ Function.Injective (rankMix (U head slope s) (s e) f.val)).card =
    Fintype.card (joint head slope s t) *
      (univ.filter fun f : RankTrial (U head slope s) t =>
        ¬ Function.Injective (rankMix (U head slope s) (s e) f)).card := by
  have h := swap_frequency (joint head slope s t)
    (fun f => ¬ Function.Injective (rankMix (U head slope s) (s e) f)) (by
    intro g
    obtain ⟨f, hf⟩ := extend_edge head slope s sep nz e g
    refine ⟨f, fun z => ?_⟩
    have eq : rankMix (U head slope s) (s e) (z+g) =
        rankMix (U head slope s) (s e) (z+f.val) := by
      apply LinearMap.ext
      intro x
      simp [rankMix, hf]
    rw [eq])
  convert h using 2 <;> apply congrArg Finset.card <;> ext <;> simp

/-- A single additive family has the original aggregate rank guarantee.
The double count adapts `Green40Record.RFChar.rank_average`. -/
theorem joint_average [Fintype E] (sep : Separated head s) (nz : ∀ e a, (s e a).2 ≠ 0)
    (jp : 1 ≤ j) (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (uniq : ∀ e f, (∀ a, ∃ b, s e a = s f b) → e = f) (large : j ≤ Fintype.card K) :
    ∃ f : joint head slope s (2*Fintype.card Y), (Fintype.card K-1) *
      (univ.filter (fun e => ¬ Function.Injective (rankMix (U head slope s) (s e) f.val))).card
      ≤ 2*Fintype.card E := by
  let t := 2*Fintype.card Y
  let T := U head slope s
  have sep' : ∀ e f, head e = head f → ∀ a b, s e a = s f b → e = f :=
    fun e f h a b g => (sep e f h a b (congrArg Prod.fst g)).1
  have span (e : E) : Fintype.card K^(j*t) ≤
      Fintype.card (⨆ a, T (s e a) : Submodule K (Ambient K Y j)) := by
    unfold T
    rw [span_U (head:=head) (slope:=slope) (s:=s) jp inj sep' uniq,card_cut jp]
  have edge (e : E) : (Fintype.card K-1) *
      (univ.filter (fun f : joint head slope s t =>
        ¬ Function.Injective (rankMix (U head slope s) (s e) f.val))).card ≤
        2*Fintype.card (joint head slope s t) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α:=RankTrial (U head slope s) t))
    rw [mul_left_comm, joint_failure head slope s sep nz e t, mul_left_comm]
    have h := rank_bound T (s e) t (card_U head slope s) (span e) large
    have h' := Nat.mul_le_mul_left (Fintype.card (joint head slope s t)) h
    conv_rhs at h' => rw [mul_left_comm, mul_comm (Fintype.card (joint head slope s t)),
      mul_left_comm]
    convert h' using 3
    apply congrArg Finset.card
    ext
    simp [T]
  let p := fun (e : E) (f : joint head slope s t) =>
    ¬ Function.Injective (rankMix T (s e) f.val)
  have step := sum_le_sum (s:=univ) fun e _ => edge e
  have bound :
      (∑ f : joint head slope s t, (Fintype.card K-1)*(univ.filter fun e => p e f).card) ≤
      ∑ _ : joint head slope s t, 2*Fintype.card E := by
    rw [←mul_sum,←swap_count _ _ p,sum_const,smul_eq_mul,card_univ]
    rw [←mul_sum,sum_const,smul_eq_mul,card_univ] at step
    exact step.trans_eq (by ring)
  obtain ⟨f,_,h⟩ := exists_le_of_sum_le univ_nonempty bound
  exact ⟨f,h⟩

/-- Exact sums at distinct physical positions with nonzero changes of symbol. -/
def reachable {J G : Type} [AddCommGroup G] [Fintype G] (w : J → B →+ G) (r : ℕ) :
    Finset G :=
  univ.filter fun z => ∃ (p : Fin r ↪ J) (a : Fin r → B),
    (∀ i, a i ≠ 0) ∧ ∑ i, w (p i) (a i) = z

/-- Lift a collection of disjoint representations at each good head.
If at most a fraction 1/n of heads are missing, at most a fraction
2/n of outputs are missed by exact sums from the additive family. -/
theorem joint_place [Fintype E] [AddCommGroup Y] {n l : ℕ}
    (u : I → B →+ Y)
    (sep : Separated head s) (nz : ∀ e a, (s e a).2 ≠ 0)
    (heads : ∀ e, ∑ a, u (s e a).1 (s e a).2 = head e)
    (jp : 1 ≤ j) (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (uniq : ∀ e f, (∀ a, ∃ b, s e a = s f b) → e = f)
    (large : j ≤ Fintype.card K) (big : 3*n+1 ≤ Fintype.card K)
    (room : l ≤ Fintype.card Y) (few : n*l ≤ Fintype.card Y)
    (size : Fintype.card E = (Fintype.card Y-l)*Fintype.card K) :
    ∃ w : I × (Fin (2*Fintype.card Y) → K) → B →+ Y × Ambient K Y j,
      n*(reachable w j)ᶜ.card ≤ 2*Fintype.card (Y × Ambient K Y j) := by
  obtain ⟨f,bound⟩ := joint_average head slope s sep nz jp inj uniq large
  let w : I × (Fin (2*Fintype.card Y) → K) → B →+ Y × Ambient K Y j :=
    fun p => AddMonoidHom.mk' (fun b => (u p.1 b, (f.val (p.1,b) p.2).val))
      (fun a b => Prod.ext (map_add (u p.1) a b) (f.property p.1 a b p.2))
  let S := univ.filter fun e => Function.Injective (rankMix (U head slope s) (s e) f.val)
  have hits (e : E) (he : e ∈ S) (z) (hz : z ∈ mark j (head e) (slope e)) :
      (head e,z) ∈ reachable w j := by
    obtain ⟨x,hx⟩ := cut_hit (head:=head) (slope:=slope) (s:=s) (e:=e) (f:=f.val)
      jp (mem_filter.mp he).2 (mem_mark.mp hz).1
    let p : Fin j ↪ I × (Fin (2*Fintype.card Y) → K) :=
      ⟨fun a => ((s e a).1,x a),fun a b h =>
        (sep e e rfl a b (congrArg (fun v : I × (Fin (2*Fintype.card Y) → K) => v.1) h)).2⟩
    simp only [reachable,mem_filter,mem_univ,true_and]
    refine ⟨p,fun a => (s e a).2,nz e,?_⟩
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact heads e
    · rw [Prod.snd_sum]
      exact hx
  have hit := mark_count jp head slope inj S (reachable w j) hits
  refine ⟨w,?_⟩
  rw [Fintype.card_prod,card_ambient K Y jp]
  refine mark_error big (by have : 0 < Fintype.card Y := Fintype.card_pos
                            positivity) room few size ?_ bound hit
  unfold S
  rw [card_filter_add_card_filter_not,card_univ]

end
end TruthMines.Results.QaryPartitions
