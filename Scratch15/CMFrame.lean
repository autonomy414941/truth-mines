module

public import Scratch15.CMAxes

/-! The two dimension counts needed after the split-CM comparison. -/

public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Projection.CM.Frames

variable {H V : Type*} [AddCommGroup H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {A : Action H V} (F : Frames A) (p : Phase H) {b : ℕ}

theorem field_rows (v : Fin (4*b) → V) (hv : Orthonormal ℝ v)
    (h : ∀ a, ∑ i, ⟪A.T a (v i), v i⟫ = ((4*b : ℕ) : ℝ) * p.c a) :
    ∃ y : Fin (2*b) → V, Orthonormal ℝ y ∧ ∀ i, F.L (y i) = F.R (y i) := by
  have hr := F.trace_bound v hv.linearIndependent _ h
  rw [Fintype.card_fin] at hr
  have hm : 2*b ≤ Module.finrank ℝ (F.axes p) := by omega
  let w := (stdOrthonormalBasis ℝ (F.axes p)) ∘ Fin.castLEEmb hm
  have hw : Orthonormal ℝ w := (stdOrthonormalBasis ℝ (F.axes p)).orthonormal.comp
    (Fin.castLEEmb hm) (Fin.castLEEmb hm).injective
  exact ⟨fun i => (w i).val, ⟨fun i => hw.1 i, fun i j hij => hw.2 hij⟩,
    fun i => (F.mem.mp (w i).property).2⟩

theorem paired_rows (v : Fin (4*b) → V) (hv : Orthonormal ℝ v)
    (h : ∀ a, ∑ i, ⟪A.T a (v i), v i⟫ = ((4*b : ℕ) : ℝ) * p.c a)
    (hn : ∃ g, p.s g ≠ 0) :
    ∃ y : Fin b → V, (∀ i, F.L (y i) = F.R (y i)) ∧
      ∀ (i j : Fin b) (g h : H),
        ⟪A.T g (y i), A.T h (y j)⟫ = if i = j then p.c (g-h) else 0 := by
  obtain ⟨u,hu⟩ := hn
  have hr := F.trace_bound v hv.linearIndependent _ h
  rw [Fintype.card_fin] at hr
  obtain ⟨y,hy,hg⟩ := character_axes A p (S := F.axes p) (fun _ h => (F.mem.mp h).1) hu b (by omega)
  exact ⟨y, fun i => (F.mem.mp (hy i)).2, hg⟩

end Projection.CM.Frames
