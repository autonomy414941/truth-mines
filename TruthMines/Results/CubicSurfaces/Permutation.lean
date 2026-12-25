module

public import TruthMines.Results.CubicSurfaces.ChartBound

@[expose] public section

/-! # Moving a regular point to an affine chart -/

open Finset MvPolynomial
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section
namespace TruthMines.Results.CubicSurfaces

abbrev Perm := Equiv.Perm (Fin 4)

def permute (e : Perm) (x : Point) : Point := x ∘ e.symm

private lemma moved (i j : Fin 4) (h : i ≠ j) : ∃ e : Perm, e i = 3 ∧ e j = 2 := by
  let f := Equiv.swap i 3
  have hf : f i = 3 := Equiv.swap_apply_left _ _
  have hn : (3 : Fin 4) ≠ f j := fun hh => h (f.injective (hf.trans hh))
  refine ⟨f.trans (Equiv.swap (f j) 2), ?_, ?_⟩
  · rw [Equiv.trans_apply, hf, Equiv.swap_apply_of_ne_of_ne hn (by decide)]
  · exact Equiv.swap_apply_left _ _

variable {F : Form} {x : Point}

lemma value_perm {R : Type} [Field R] (F : Form) (e : Perm) (u : Vec R) :
    value (rename e F) u = value F (u ∘ e) := by
  rw [value, map_rename, eval_rename]
  rfl

lemma Smooth.perm (hs : Smooth F) (e : Perm) : Smooth (rename e F) :=
  ProjectiveSmooth.perm hs e

lemma Smooth.regular (hs : Smooth F) (hx : x ≠ 0) : ∃ j, part F j x ≠ 0 :=
  ProjectiveSmooth.regular hs hx

lemma OffLines.perm (ho : OffLines F x) (e : Perm) :
    OffLines (rename e F) (permute e x) := by
  intro v hv
  obtain ⟨c, hc⟩ := ho (v ∘ e) fun t => by
    simpa [value_perm, permute, Function.comp_def] using hv t
  exact ⟨c, fun i => by simpa [permute] using hc (e.symm i)⟩

lemma exists_chart {B : ℕ} (h : F.IsHomogeneous 3) (hs : Smooth F)
    (hx : x ≠ 0) (hb : Small B x) (he : eval x F = 0) (ho : OffLines F x) :
    ∃ e : Perm, Chart (rename e F) B (permute e x) := by
  obtain ⟨j, hj⟩ := hs.regular hx
  obtain ⟨i, hi, hij⟩ : ∃ i, x i ≠ 0 ∧ i ≠ j := by
    by_contra! hn
    have hu := euler_deg F h x he
    rw [sum_eq_single j (fun i _ hij => by
      have : x i = 0 := by_contra fun hh => hij (hn i hh)
      rw [this, zero_mul]) (by simp)] at hu
    apply hx
    ext i
    by_cases h' : i = j
    · exact h' ▸ (mul_eq_zero.mp hu).resolve_right hj
    exact by_contra fun hh => h' (hn i hh)
  obtain ⟨e, hi', hj'⟩ := moved i j hij
  refine ⟨e, fun k => hb _, ?_, ?_, ?_, ho.perm e⟩
  · simpa [permute, ← hi'] using hi
  · simpa [eval_rename, permute, Function.comp_def] using he
  · rw [part, ← hj', pderiv_rename e.injective, eval_rename]
    simpa [part, permute, Function.comp_def] using hj

end TruthMines.Results.CubicSurfaces
