module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import Mathlib.MeasureTheory.Integral.Pi
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart

/-!
# Doubling all side lengths without a parity assumption

Partition the larger torus into sixteen copies of the given one.
The reindexing preserves product Haar measure exactly. Away from the
last site in each coordinate it also preserves the relevant shifts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

namespace Cover

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

abbrev doubled (L : Fin 4 → ℕ) : Fin 4 → ℕ := fun i => 2 * L i

abbrev Label := Fin 4 → Fin 2

def put {m : ℕ} (b : Fin 2) (x : ZMod m) : ZMod (2 * m) :=
  ((b.val * m + x.val : ℕ) : ZMod (2 * m))

private theorem put_val {m : ℕ} [NeZero m] (b : Fin 2) (x : ZMod m) :
    (put b x).val = b.val * m + x.val := by
  have := x.val_lt
  apply ZMod.val_natCast_of_lt
  fin_cases b <;> simp <;> omega

private theorem put_inj {m : ℕ} [NeZero m] {b c : Fin 2} {x y : ZMod m}
    (h : put b x = put c y) : b = c ∧ x = y := by
  have he := congrArg ZMod.val h
  rw [put_val, put_val] at he
  have hx := x.val_lt
  have hy := y.val_lt
  have ht : b = c := by
    fin_cases b <;> fin_cases c <;> simp at he ⊢ <;> omega
  subst c
  exact ⟨rfl, ZMod.val_injective _ (Nat.add_left_cancel he)⟩

private theorem put_step {m : ℕ} [NeZero m] (b : Fin 2) (x : ZMod m) (h : x ≠ -1) :
    put b (x + 1) = put b x + 1 := by
  have hne : x.val ≠ m - 1 := by
    intro he
    have ht : ((x.val + 1 : ℕ) : ZMod m) = 0 := by
      have hp := NeZero.pos m
      rw [show x.val + 1 = m by omega]
      simp
    have hz : x + 1 = 0 := by simpa using ht
    exact h (eq_neg_of_add_eq_zero_left hz)
  have hv := x.val_lt
  have hs : (x + 1).val = x.val + 1 := by
    have hh := ZMod.val_natCast_of_lt (show x.val + 1 < m by omega)
    simpa using hh
  simp [put, hs, add_assoc]

def join (L : Fin 4 → ℕ) : Label × Site4D L → Site4D (doubled L) :=
  fun z i => put (z.1 i) (z.2 i)

theorem join_inj : Function.Injective (join L) := by
  intro a b h
  have he (i : Fin 4) : a.1 i = b.1 i ∧ a.2 i = b.2 i := put_inj (congrFun h i)
  exact Prod.ext (funext fun i => (he i).1) (funext fun i => (he i).2)

theorem card_eq (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] :
    Fintype.card (Site4D (doubled L)) = Fintype.card Label * Fintype.card (Site4D L) := by
  simp only [Site4D, Label, doubled, Fintype.card_pi, ZMod.card, Fintype.card_fin,
    Finset.prod_mul_distrib]

def site (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] :
    Label × Site4D L ≃ Site4D (doubled L) :=
  Equiv.ofBijective (join L) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨join_inj, (Fintype.card_prod _ _).trans (card_eq L).symm⟩)

theorem site_shift (b : Label) (x : Site4D L) (i : Fin 4) (h : x i ≠ -1) :
    site L (b, shiftSite x i) = shiftSite (site L (b, x)) i := by
  change join L _ = shiftSite (join L _) i
  funext j
  by_cases hj : j = i
  · subst j
    simp [shiftSite, join, put_step _ _ h]
  simp [shiftSite, join, hj]

def link (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] :
    Label × Link4D L ≃ Link4D (doubled L) :=
  (Equiv.prodAssoc _ _ _).symm.trans ((site L).prodCongr (Equiv.refl _))

def split (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] :
    GaugeConfig N (doubled L) ≃ᵐ (Label → GaugeConfig N L) :=
  (MeasurableEquiv.piCongrLeft (fun _ => SUN N) (link L).symm).trans
    (MeasurableEquiv.curry _ _ _)

theorem split_apply (U : GaugeConfig N (doubled L)) (b : Label) (x : Site4D L) (i : Fin 4) :
    split N L U b (x, i) = U (site L (b, x), i) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (link L).symm (β := fun _ => SUN N)
    U (link L (b, x, i))
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem split_haar (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] :
    MeasurePreserving (split N L) (configHaar N (doubled L))
      (Measure.pi fun _ : Label => configHaar N L) :=
  (measurePreserving_curry_pi (fun _ : Label × Link4D L => sunHaar N)).comp
    (measurePreserving_piCongrLeft (fun _ => sunHaar N) (link L).symm)

end Cover

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
