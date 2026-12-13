import TruthMines.CubicSurfaces.Estimate

/-! # Arbitrarily large samples satisfying the global estimate -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
  TruthMines.Core.NumberTheory.Vojta.Unbounded
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {ι : Type} {m K l n : ℕ} [NeZero m]

structure Clean (w : Batch F m K l n) : Prop where
  base : ∀ j, w.coord j ≠ 0
  last : ∀ i, w.last i ≠ 0
  shear : ∀ i, CubicSurfaces.shear w.coord i ≠ 0

lemma supply (h : F.IsHomogeneous 3) {u : Ultrafilter ι} {w : ι → Batch F m K l n}
    (ht : Tendsto (fun i => (w i).size) u atTop) (hi : AlgebraicIndependent ℚ (coordinates u w)) :
    ∀ᶠ i in u, Clean (w i) ∧ Estimate (w i) := by
  let z := coordinates u w
  let c := extension u w
  let E := generated z c
  let φ : E →+* Limit u := E.val.toRingHom
  have : Algebra.EssFiniteType ℚ E := fin_generated z c
  have d : Link u w φ (basePoints z c) (otherPoints z c) := ⟨rfl,rfl⟩
  have s := model h hi
  have he := d.estimate h s (tendsto_scale ht) (cheap ht)
  have hc : ∀ᶠ i in u, ∀ j, (w i).coord j ≠ 0 :=
    eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp (hi.ne_zero j)
  have hl : ∀ᶠ i in u, ∀ j, (w i).last j ≠ 0 :=
    eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp (extension_ne h hi j)
  have hs : ∀ᶠ i in u, ∀ j, shear (w i).coord j ≠ 0 := by
    refine eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp ?_
    rw [show (Ultrafield.mk (u := u) fun i => shear (w i).coord j) = _ from d.shearval j]
    exact (map_ne_zero_iff φ φ.injective).mpr (shear_ne s.basis j)
  filter_upwards [hc,hl,hs,he] with i a b c e
  exact ⟨⟨a,b,c⟩,e⟩

theorem few_of_estimate (h : F.IsHomogeneous 3) (hl : budget n ≤ l)
    (hk : budget n + (K+3) ≤ stock l n)
    (e : ∃ X₀, ∀ w : Batch F m K l n, X₀ ≤ w.size → Clean w → Estimate w → False) :
    Few F K l n := by
  apply few_of_limits (m := m) h hl hk
  intro ι u w ht hi
  obtain ⟨X₀,h₀⟩ := e
  obtain ⟨i,hx,hc,he⟩ :=
    ((ht.eventually (eventually_ge_atTop X₀)).and (supply h ht hi)).exists
  exact h₀ (w i) hx hc he

end CubicSurfaces
