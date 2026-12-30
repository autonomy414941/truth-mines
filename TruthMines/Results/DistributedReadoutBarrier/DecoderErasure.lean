module
public import TruthMines.Results.DistributedReadoutBarrier.ChoiChart

/-! A second route from a gate table to exact uniformity. For fixed
syndrome the norm of an open row contraction is the expectation of
a rank-one operator on the erased input subsystem. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.OperatorTheory.ManyBody.Detectability.Internal.WindowKernels

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {m k : ℕ} {ε : ℝ} {D : ChoiTest α}


private def probe {h : ℕ} (b : Fin h → ℂ) : Op (Fin h) :=
  Matrix.of fun j k => b j * star (b k)

omit [Fintype α] [DecidableEq α] in
private theorem applied_probe (D : ChoiTest α) (b : Fin D.h → ℂ) (y : Fin D.o)
    (h : Fin D.h) (x : Fin D.i) :
    (inflate (Equiv.refl (Fin D.h × Fin D.i)) (probe b) *ᵥ D.reverse y) (h,x) =
      b h * star (∑ j, b j * D.gate y (j,x)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, star_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp [inflate_apply, probe, ChoiTest.reverse]
    ring
  · intro l _ hl
    simp [inflate_apply, Ne.symm hl]

omit [Fintype α] [DecidableEq α] in
private theorem probe_value (D : ChoiTest α) (b : Fin D.h → ℂ) (y : Fin D.o) :
    overlap (D.reverse y)
      (inflate (Equiv.refl (Fin D.h × Fin D.i)) (probe b) *ᵥ D.reverse y) =
      ((∑ x, ‖∑ j, b j * D.gate y (j,x)‖^2 : ℝ) : ℂ) := by
  unfold overlap dotProduct
  rw [Fintype.sum_prod_type, sum_comm, Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  simp only [applied_probe, Pi.star_apply]
  let r := ∑ j, b j * D.gate y (j,x)
  apply Eq.trans (b := star r * r)
  · change _ = star r * ∑ j, b j * D.gate y (j,x)
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [ChoiTest.reverse, star_star]
    unfold r
    ring
  · rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

omit [Fintype α] [DecidableEq α] in
private theorem row_norms (D : ChoiTest α) {q : ℕ}
    (out : Fin D.s × Fin q ≃ Fin D.o)
    (hc : ∀ (z : Fin q) (P : Op (Fin D.h)), ∃ w : ℂ, ∀ a b : Fin D.s,
      overlap (D.reverse (out (a,z)))
        (inflate (Equiv.refl (Fin D.h × Fin D.i)) P *ᵥ D.reverse (out (b,z))) =
        if a = b then w else 0)
    (b : Fin D.h → ℂ) (z : Fin q) (a a' : Fin D.s) :
    (∑ x, ‖∑ h, b h * D.gate (out (a,z)) (h,x)‖^2) =
      ∑ x, ‖∑ h, b h * D.gate (out (a',z)) (h,x)‖^2 := by
  obtain ⟨w,hw⟩ := hc z (probe b)
  apply Complex.ofReal_injective
  rw [← probe_value, ← probe_value, hw a a, hw a' a', ite_eq_left rfl, ite_eq_left rfl]

private theorem report_fibres (D : ChoiTest α) {q : ℕ}
    (out : Fin D.s × Fin q ≃ Fin D.o) (hl : ∀ a z, D.label (out (a,z)) = a)
    (v : α → ℂ) (a : Fin D.s) :
    symbolMass D.contact v a = ∑ z, ∑ l : Fin q, ∑ x,
      ‖v (D.loc.symm (z, out (a,l), x))‖^2 := by
  change (∑ p, if D.word p = a then ‖v p‖^2 else 0) = _
  rw [← D.loc.symm.sum_comp (fun p =>
    if D.word p = a then ‖v p‖^2 else 0), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type, ← out.sum_comp, Fintype.sum_prod_type]
  simp [ChoiTest.word,hl, sum_ite_irrel]

public theorem private_flat (hf : D.form) (hp : D.erases)
    {u : α → ℂ} (hu : rowProjector D.pre *ᵥ u = 0) (a a' : Fin D.s) :
    symbolMass D.contact u a = symbolMass D.contact u a' := by
  obtain ⟨q,out,hl,hc⟩ := hp
  obtain ⟨b,hb⟩ := boundary_expansion hf hu
  rw [report_fibres D out hl, report_fibres D out hl]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro l _
  simp_rw [hb]
  exact row_norms D out hc (fun h => b h z) l a a'

public theorem choi_coverage (hD : D.valid) (hs : D.light ε)
    (v : α → ℂ) (h : D.parent *ᵥ v = 0) :
    goodMass D.contact v ≤ ε^2 * vectorNormSq v := by
  rcases hD with ⟨hf,hf'|hp⟩
  · exact kernel_pass (choi_valid hf hf') hs h
  · obtain ⟨u,hu,rfl⟩ := (tilted_boundary hf v).mp h
    exact pass_of_flat (D := D.contact) hs u (private_flat hf hp hu)

end
end TruthMines.Results.DistributedReadoutBarrier
