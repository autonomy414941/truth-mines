module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.ZMod.Basic

/-!
# Cyclic coordinates in prime degree

Apply Cauchy's theorem in the permutation image, allowing a kernel
on the original action.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open Equiv MulAction

variable (G : Type*) [Group G] {X : Type*} [Fintype X] [MulAction G X]
    [IsPretransitive G X]

theorem orbit_count [Fintype G] (x : X) [Fintype (stabilizer G x)] :
    Fintype.card X * Fintype.card (stabilizer G x) = Fintype.card G := by
  classical
  simpa only [orbit_eq_univ, Fintype.card_setUniv]
    using card_orbit_mul_card_stabilizer_eq_card_group G x

theorem coordinates {p : ℕ} [hp : Fact p.Prime] (hX : Fintype.card X = p)
    (x : X) :
    ∃ e : ZMod p ≃ X, e 0 = x ∧ ∀ a, ∃ g : G, ∀ b, g • e b = e (a+b) := by
  classical
  let H := (toPermHom G X).range
  have : IsPretransitive H X := by
    constructor
    intro u v
    obtain ⟨g,hg⟩ := exists_smul_eq G u v
    exact ⟨(toPermHom G X).rangeRestrict g,hg⟩
  have hd : p ∣ Fintype.card H := ⟨_, hX ▸ (orbit_count H x).symm⟩
  obtain ⟨s,hs⟩ := exists_prime_orderOf_dvd_card p hd
  let σ : Perm X := s.val
  have ho : orderOf σ = p := (Subgroup.orderOf_coe s).trans hs
  have hc : σ.IsCycle := Perm.isCycle_of_prime_order'' (hX.symm ▸ hp.out) (ho.trans hX.symm)
  have he : σ.support = Finset.univ :=
    Finset.eq_univ_of_card _ (hc.orderOf.symm.trans (ho.trans hX.symm))
  have hm (y : X) : σ y ≠ y := Perm.mem_support.mp (by rw [he]; exact Finset.mem_univ _)
  let f (a : ZMod p) := (σ ^ a.val) x
  have hf (n : ℕ) : f (n : ZMod p) = (σ^n) x := by
    unfold f
    rw [ZMod.val_natCast, ← ho, pow_mod_orderOf]
  have hb : Function.Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, (ZMod.card p).trans hX.symm⟩
    intro y
    obtain ⟨n,_,hn⟩ := (hc.sameCycle (hm x) (hm y)).exists_pow_eq'
    exact ⟨n, (hf n).trans hn⟩
  refine ⟨Equiv.ofBijective f hb, show f 0 = x from by simp [f], fun a => ?_⟩
  obtain ⟨g,hg⟩ : ∃ g, toPermHom G X g = σ := s.property
  refine ⟨g ^ a.val,fun b => ?_⟩
  change toPermHom G X (g ^ a.val) (f b) = f (a+b)
  rw [map_pow, hg, show a+b = ((a.val+b.val : ℕ) : ZMod p) by simp, hf, pow_add]
  rfl

end TruthMines.Results.UnitLengths
