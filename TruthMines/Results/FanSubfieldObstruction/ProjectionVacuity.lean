module

public import TruthMines.Results.FanSubfieldObstruction.SubfieldArcKernel

/-!
# Vacuity of projected kernels for rational arcs

Fan's lift for a hypothetical `(q + 2)`-arc in `PG(r + 2, q)` is `e = q - 2r - 1`.
Projecting such an arc from one of its points gives a `(q + 1)`-arc in `PG(r + 1, q)`.
Every `(q + 1)`-arc over `F_q`, `q` odd, already has a nowhere-zero left-kernel vector of
`M^{↑e}` at exactly this lift (`oval_arc_chowdhury_kernel`). So the kernel carries no
information about such projections: rigidity "deficient `(q + 1)`-arc ⇒ normal rational curve"
over `F_q` is equivalent to the bare classification of `(q + 1)`-arcs
(`deficient_oval_rigidity_iff_classification`). That classification gives the nonexistence of
`(q + 2)`-arcs one dimension up by gluing two projections (`no_long_arc_of_oval_classification`),
and does not use the kernel. A kernel proof of the MDS case therefore has to use the parent arc
itself and cannot descend through projected kernels.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

namespace TruthMines.FanSubfieldObstruction

open Finset TruthMines.ArcMatrixKernelRigidity

section ProjectionVacuity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A normal rational curve over a finite field of order `q` carries at most `q + 1` points. -/
theorem card_le_of_liesOnNRC {m k : ℕ} {v : Fin m → Fin k → F} (hv : LiesOnNRC v) :
    m ≤ Fintype.card F + 1 := by
  classical
  obtain ⟨_, _, u, w, -, -, hpd, -⟩ := hv
  let f : Fin m → Option F := fun i => if w i = 0 then none else some (u i / w i)
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h := hpd i j hne
    by_cases hi : w i = 0 <;> by_cases hj : w j = 0
    · exact h (by rw [hi, hj]; ring)
    · simp [f, hi, hj] at hij
    · simp [f, hi, hj] at hij
    · simp only [f, hi, hj, ite_false, Option.some.injEq] at hij
      rw [div_eq_div_iff hi hj] at hij
      exact h (by linear_combination hij)
  have hc := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_option] using hc

/-- Every `(q + 1)`-arc in `PG(r + 1, q)`, `q` odd, has a nowhere-zero left-kernel vector of
Chowdhury's matrix at Fan's lift `e = q - 2r - 1` of the dimension above. -/
theorem oval_arc_chowdhury_kernel (hodd : Odd (Fintype.card F)) {r : ℕ}
    (hr : 2 * r + 1 ≤ Fintype.card F)
    {v : Fin (Fintype.card F + 1) → Fin (r + 2) → F} (hv : IsArc v) :
    ∃ y : Finset (Fin (Fintype.card F + 1)) → F,
      (∀ C : Finset (Fin (Fintype.card F + 1)), C.card = r + 1 → y C ≠ 0) ∧
      InChowdhuryLeftKernel v (Fintype.card F - 2 * r - 1) y := by
  obtain ⟨h1, h2⟩ := subfield_arc_chowdhury_kernel_sq (K := F) hodd (RingHom.id F)
    (m := Fintype.card F + 1) (r := r) (e := Fintype.card F - 2 * r - 1)
    (by omega) (by omega) hv
  exact ⟨_, h1, h2⟩

/-- The whole projection ladder is vacuous at the lift of the first open characteristic-three
dimension. If `q = 3e + 3` (so `e = 3^(h-1) - 1` when `q = 3^h`), then for every dimension
`r + 1`, every `F_q`-rational arc of size `r + 2e + 3` in `PG(r + 1, q)` has a nowhere-zero
left-kernel vector of `M^{↑e}`. These are exactly the sizes reached from a hypothetical
`(q + 2)`-arc in `PG(e + 3, q)` by successive projections. -/
theorem ladder_arc_chowdhury_kernel (hodd : Odd (Fintype.card F)) {e r : ℕ}
    (hq : Fintype.card F = 3 * e + 3)
    {v : Fin (r + 2 * e + 3) → Fin (r + 2) → F} (hv : IsArc v) :
    ∃ y : Finset (Fin (r + 2 * e + 3)) → F,
      (∀ C : Finset (Fin (r + 2 * e + 3)), C.card = r + 1 → y C ≠ 0) ∧
      InChowdhuryLeftKernel v e y := by
  obtain ⟨h1, h2⟩ := subfield_arc_chowdhury_kernel_sq (K := F) hodd (RingHom.id F)
    (m := r + 2 * e + 3) (r := r) (e := e) (by omega) (by omega) hv
  exact ⟨_, h1, h2⟩

/-- Over `F_q`, `q` odd, kernel rigidity for `(q + 1)`-arcs at Fan's lift is equivalent to the
classification of all `(q + 1)`-arcs as normal rational curves. -/
theorem deficient_oval_rigidity_iff_classification (hodd : Odd (Fintype.card F)) {r : ℕ}
    (hr : 2 * r + 1 ≤ Fintype.card F) :
    (∀ w : Fin (Fintype.card F + 1) → Fin (r + 2) → F, IsArc w →
        (∃ y : Finset (Fin (Fintype.card F + 1)) → F,
          InChowdhuryLeftKernel w (Fintype.card F - 2 * r - 1) y ∧
            ∃ C : Finset (Fin (Fintype.card F + 1)), C.card = r + 1 ∧ y C ≠ 0) →
        LiesOnNRC w) ↔
      ∀ w : Fin (Fintype.card F + 1) → Fin (r + 2) → F, IsArc w → LiesOnNRC w := by
  constructor
  · intro h w hw
    obtain ⟨y, hne, hy⟩ := oval_arc_chowdhury_kernel hodd hr hw
    have hcard : r + 1 ≤ (univ : Finset (Fin (Fintype.card F + 1))).card := by
      simp only [card_univ, Fintype.card_fin]; omega
    obtain ⟨C, -, hC⟩ := exists_subset_card_eq hcard
    exact h w hw ⟨y, hy, C, hC, hne C hC⟩
  · intro h w hw _
    exact h w hw

/-- Segre–Thas lifting: if every `(q + 1)`-arc in `PG(k - 1, q)` lies on a normal rational
curve, then `PG(k, q)` has no `(q + 2)`-arc. -/
theorem no_long_arc_of_oval_classification {k : ℕ} (hk : 3 ≤ k)
    (hkq : k + 2 ≤ Fintype.card F + 1)
    (hcl : ∀ w : Fin (Fintype.card F + 1) → Fin k → F, IsArc w → LiesOnNRC w) :
    ¬ ∃ v : Fin (Fintype.card F + 1 + 1) → Fin (k + 1) → F, IsArc v := by
  rintro ⟨v, hv⟩
  have h01 : (0 : Fin (Fintype.card F + 1 + 1)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hk' : k ≤ Fintype.card F + 1 := by omega
  have hn := nrc_gluing_of_two_projections hk hkq hv h01
    (hcl _ (isArc_projectFrom hk' hv 0)) (hcl _ (isArc_projectFrom hk' hv 1))
  have := card_le_of_liesOnNRC hn
  omega

/-- Combined form: over `F_q`, `q` odd, if every `(q + 1)`-arc in `PG(r + 1, q)` whose
Chowdhury matrix at Fan's lift is rank-deficient lies on a normal rational curve, then
`PG(r + 2, q)` has no `(q + 2)`-arc; and the deficiency hypothesis is automatic. -/
theorem no_long_arc_of_deficient_oval_rigidity (hodd : Odd (Fintype.card F)) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : 2 * r + 1 ≤ Fintype.card F) (hrq : r + 3 ≤ Fintype.card F)
    (h : ∀ w : Fin (Fintype.card F + 1) → Fin (r + 2) → F, IsArc w →
        (∃ y : Finset (Fin (Fintype.card F + 1)) → F,
          InChowdhuryLeftKernel w (Fintype.card F - 2 * r - 1) y ∧
            ∃ C : Finset (Fin (Fintype.card F + 1)), C.card = r + 1 ∧ y C ≠ 0) →
        LiesOnNRC w) :
    ¬ ∃ v : Fin (Fintype.card F + 1 + 1) → Fin (r + 2 + 1) → F, IsArc v :=
  no_long_arc_of_oval_classification (by omega) (by omega)
    ((deficient_oval_rigidity_iff_classification hodd hr).mp h)

end ProjectionVacuity

end TruthMines.FanSubfieldObstruction
