module

public import TruthMines.Results.BooleanMinors.Degree
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors

open Filter

def U : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
instance : U.NeBot := by unfold U; infer_instance

theorem large (n : ℕ) : ∀ᶠ i in U, n < i :=
  (eventually_gt_atTop n).filter_mono (Ultrafilter.of_le _)

open scoped Classical in
def lim (g : ℕ → Bit) : Bit := if ∀ᶠ i in U, g i = 0 then 0 else 1

theorem lim_spec (g : ℕ → Bit) : ∀ᶠ i in U, g i = lim g := by
  unfold lim
  split
  next h => exact h
  next h =>
    have hn : ∃ᶠ i in U, g i ≠ 0 := by
      intro hh
      exact h (hh.mono (fun _ z => not_not.mp z))
    have hh : ∀ᶠ i in U, g i ≠ 0 := Ultrafilter.frequently_iff_eventually.mp hn
    exact hh.mono (fun i hi => (bits _).resolve_left hi)

theorem lim_eq {g : ℕ → Bit} {a : Bit} (h : ∀ᶠ i in U, g i = a) : lim g = a := by
  obtain ⟨_,e,q⟩ := ((lim_spec g).and h).exists
  exact e.symm.trans q

theorem lim_congr {f g : ℕ → Bit} (h : ∀ᶠ i in U, f i = g i) : lim f = lim g :=
  lim_eq ((h.and (lim_spec g)).mono (fun _ z => z.1.trans z.2))

theorem lim_add (f g : ℕ → Bit) : lim (fun i => f i + g i) = lim f + lim g :=
  lim_eq (((lim_spec f).and (lim_spec g)).mono (fun _ z => congrArg₂ (·+·) z.1 z.2))

theorem low_limit {V : Type} [AddCommGroup V] {n : ℕ} (f : ℕ → V → Bit)
    (h : ∀ i, Low n (f i)) : Low n fun x => lim (fun i => f i x) := by
  induction n generalizing f with
  | zero => intro x; exact lim_eq (Eventually.of_forall (fun i => h i x))
  | succ n ih =>
    intro u
    convert ih (fun i => diff u (f i)) (fun i => h i u) using 1
    ext x; exact (lim_add _ _).symm

end TruthMines.Results.BooleanMinors
