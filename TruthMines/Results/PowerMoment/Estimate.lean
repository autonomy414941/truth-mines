module

public import TruthMines.Results.PowerMoment.Transfer

/-! # Applying the arithmetic tensor theorem to all charts at once -/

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

def budget (P : ℕ → Packet ℓ K j β m) (t : ℕ) := Real.log (P t).group.X

theorem Represents.good [Fintype β] [Algebra.EssFiniteType ℚ E]
    (h : Represents s P φ) (hm : K*(Fintype.card β + 1)+3 ≤ m)
    (ht : Tendsto (budget P) Ulim atTop)
    (hc : ∀ z : E, ∃ C, ∀ᶠ i in Ulim, height ((φ z).rep i) ≤ C * budget P i) :
    ∀ᶠ u in Ulim, (P u).Good d := by
  have cost : NegligibleFieldCost Ulim (budget P) (fun _ => ℚ) :=
    ⟨fun _ => 1, fun _ => zero_lt_one, fun _ => ht.eventually (eventually_ge_atTop _)⟩
  have hJ := relativeJacobianBound (F := fun _ => ℚ) (E := fun _ => ℚ)
    (rep_eval φ) ⟨1,fun i => (Module.finrank_self ℚ).le⟩ ht cost hc
    (kaehlerBasis s.tb) (chartFn d b x a) (fun c => s.available c)
    (fun c => jacVal (chartFn d b x a c) s.w c) (fun c => s.jacobian c) (fun c => s.jac_ne c) zero_lt_one
  have he := eventually_all.mpr fun c => eventually_all.mpr fun i =>
    Ultrafield.mk_eq_iff.mp (h.func c i)
  have he' := eventually_all.mpr fun c => Ultrafield.mk_eq_iff.mp (h.jac c)
  have hn : ∀ᶠ u in Ulim, ∀ c i, (P u).fn d c i ≠ 0 := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun i => ?_
    apply Ultrafield.mk_ne_zero.mp
    change up Ulim _ ≠ 0
    rw [h.func,map_ne_zero_iff φ φ.injective]
    exact s.available c i
  filter_upwards [hJ,h.correct,he,he',hn] with u hu ht he he' hn
  refine ⟨hm,ht,hn,fun sel => ?_⟩
  specialize hu sel
  rw [charge_self,zero_add,one_mul] at hu
  have hf (c) : (P u).fn d c = fun i => (φ (chartFn d b x a c i)).rep u := funext (he c)
  simp only [Packet.gain,he',hf]
  exact hu

end PowerMoment
