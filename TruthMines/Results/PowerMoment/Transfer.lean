module

public import TruthMines.Results.PowerMoment.Packet

/-! # Transferring chart evaluations and minor identities back to the integers -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
  TruthMines.Core.NumberTheory.Vojta.Unbounded
open scoped Classical
noncomputable section
namespace PowerMoment

variable {E β : Type} [Field E] [CharZero E] {m d ℓ K j : ℕ}
  {b : β → E} {x : Fin m → J → E} {a : J → E}
  {s : System ℓ d b x a} {P : ℕ → Packet ℓ K j β m} {φ : E →+* L}

private lemma pass_sub (p q : ℕ → ℚ) :
    up Ulim (fun u => p u - q u) = up Ulim p - up Ulim q := map_sub (up Ulim) p q

private lemma pass_power (p : ℕ → ℚ) :
    up Ulim (fun u => p u ^(ℓ - 1)) = up Ulim p ^(ℓ - 1) := map_pow (up Ulim) p (ℓ - 1)

private lemma pass_sum (p : ℕ → J → ℚ) :
    up Ulim (fun u => ∑ i, p u i) = ∑ i, up Ulim (fun u => p u i) := by
  rw [← map_sum]
  exact congrArg (up Ulim) (funext fun i => by simp)

namespace Represents

variable (h : Represents s P φ)
include h

lemma func (c : Chart m) (t : Idx β m d) :
    up Ulim (fun u => (P u).fn d c t) = φ (chartFn d b x a c t) := by
  rcases t with t|⟨i,t⟩
  · exact h.base t
  rcases c with ⟨_|_,k⟩ <;>
    simp only [Packet.fn,chartFn,Sum.elim_inr,adjust,Bool.false_eq_true,ite_true,ite_false,
      pass_sub,h.pts,h.refPt,map_sub]

lemma jac [Fintype β] (c : Chart m) :
    up Ulim (fun u => (P u).value d c) = φ (jacVal (chartFn d b x a c) s.w c) := by
  simp only [Packet.value,jacVal,through_mul,through_inv,through_prod,h.func,h.w,
    map_prod,map_mul,map_inv₀]

lemma correct : ∀ᶠ u in Ulim, (P u).Correct d := by
  have hn : ∀ᶠ u in Ulim, ∀ i k, (P u).w i k ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    apply Ultrafield.mk_ne_zero.mp
    change up Ulim _ ≠ 0
    rw [h.w,map_ne_zero_iff φ φ.injective]
    exact s.w_ne i k
  rcases s.dim with rfl|rfl
  · have hh (i) : ∀ᶠ u in Ulim, (P u).w i 0 = 1 ∧
        ∑ k, (P u).w i k * ((P u).x i k : ℚ)^(ℓ - 1) = 0 := by
      apply Eventually.and
      · apply Ultrafield.mk_eq_mk.mp
        exact (h.w i 0).trans (by rw [s.first,map_one]; exact (map_one (up Ulim)).symm)
      · apply Ultrafield.mk_eq_zero.mp
        change up Ulim _ = 0
        rw [pass_sum]
        simp only [through_mul,pass_power,h.w,h.pts,← map_pow,← map_mul,← map_sum,s.relation,map_zero]
    filter_upwards [hn,eventually_all.mpr hh] with u hu he using ⟨hu,.inl ⟨rfl,he⟩⟩
  · have hh (i k) : ∀ᶠ u in Ulim, (P u).w i k =
        ((P u).x i k : ℚ)^(ℓ - 1) / ((P u).x i 2 : ℚ)^(ℓ - 1) := by
      apply Ultrafield.mk_eq_mk.mp
      change up Ulim _ = up Ulim _
      simp only [h.w,s.plane,div_eq_mul_inv,through_mul,through_inv,pass_power,h.pts,map_mul,
        map_inv₀,map_pow]
    filter_upwards [hn,eventually_all.mpr fun i => eventually_all.mpr (hh i)]
      with u hu he using ⟨hu,.inr ⟨rfl,he⟩⟩

end Represents

end PowerMoment
