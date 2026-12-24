module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Polarizable
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.IntegralPeriods
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Hermitian

/-!
# Integral Riemann forms on the Kuga–Satake lattices

Clear the denominators of all pairings between the chosen integral
cycles at once and use bilinearity on their integer span.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Graph Module
open scoped TensorProduct

variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

open TruthMines.Core.Geometry.Hodge

variable {J : Module.End ℝ (ℝ ⊗[ℚ] X)} {K : Module.End ℝ (ℝ ⊗[ℚ] Y)}

namespace Frame

variable (F : Frame X J) (G : Frame Y K)

theorem rational_cycles (i : Fin F.rank) : RatCycle (F.chart.symm (F.cycles i)) := by
  intro x
  exact ⟨F.basis.repr x i,F.form_cycles x i⟩

def transferForm (E : Pairing X) : LinearMap.BilinForm ℝ (Chart F.dim) :=
  E.compl₁₂ F.chart.symm.toLinearMap F.chart.symm.toLinearMap

theorem transferForm_apply (E : Pairing X) (u v : Chart F.dim) :
    F.transferForm E u v = E (F.chart.symm u) (F.chart.symm v) := rfl

theorem imag (u : Graph.Chart F.dim) :
    F.chart.symm (Complex.I • u) = J.dualMap (F.chart.symm u) := by
  apply F.chart.injective
  rw [F.chart.apply_symm_apply,F.mul_I,F.chart.apply_symm_apply]

theorem integral_span {B : LinearMap.BilinForm ℝ (Chart F.dim)}
    (h : ∀ i j, ∃ a : ℤ, (a : ℝ) = B (F.cycles i) (F.cycles j))
    (u v : F.lattice) : ∃ a : ℤ, (a : ℝ) = B u.val v.val := by
  obtain ⟨u,hu⟩ := u
  obtain ⟨v,hv⟩ := v
  change ∃ a : ℤ, (a : ℝ) = B u v
  induction hu using Submodule.span_induction with
  | zero => exact ⟨0,by simp⟩
  | add u u' _ _ h h' =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h'
    exact ⟨a+b,by simp [ha,hb]⟩
  | smul n u _ h =>
    obtain ⟨a,ha⟩ := h
    exact ⟨n*a,by rw [Int.cast_mul,ha,map_zsmul,LinearMap.smul_apply,zsmul_eq_mul]⟩
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | zero => exact ⟨0,by simp⟩
    | add v v' _ _ g g' =>
      obtain ⟨a,ha⟩ := g
      obtain ⟨b,hb⟩ := g'
      exact ⟨a+b,by simp [ha,hb]⟩
    | smul n v _ g =>
      obtain ⟨a,ha⟩ := g
      exact ⟨n*a,by rw [Int.cast_mul,ha,map_zsmul,zsmul_eq_mul]⟩
    | mem v hv =>
      obtain ⟨j,rfl⟩ := hv
      exact h i j

theorem integral_pairing {E : Pairing X} (h : Rational E) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ (u v : F.lattice), ∃ a : ℤ,
      (a : ℝ) = ((d : ℝ) • F.transferForm E) u.val v.val := by
  choose c hc using fun ij : Fin F.rank × Fin F.rank =>
    h _ _ (F.rational_cycles ij.1) (F.rational_cycles ij.2)
  obtain ⟨d,f,hd,hf⟩ := clear c
  refine ⟨d,hd,F.integral_span ?_⟩
  intro i j
  refine ⟨f (i,j),?_⟩
  have e : E (F.chart.symm (F.cycles i)) (F.chart.symm (F.cycles j)) = (c (i,j) : ℝ) :=
    hc (i,j)
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,transferForm_apply,e]
  exact_mod_cast (hf (i,j)).symm

theorem riemann (h : Polarizable J) : Nonempty (RiemannForm F.lattice) := by
  obtain ⟨E,hE,hs,hp⟩ := h
  obtain ⟨d,hd,hi⟩ := F.integral_pairing hE.rat
  let B := (d : ℝ) • F.transferForm E
  have eq (u v) : B u v = (d : ℝ)*E (F.chart.symm u) (F.chart.symm v) := rfl
  refine ⟨⟨B,?_,?_,?_,hi⟩⟩
  · intro u
    rw [eq]
    have e := hE.skew (F.chart.symm u) (F.chart.symm u)
    rw [show E (F.chart.symm u) (F.chart.symm u) = 0 by linarith,mul_zero]
  · intro u v
    have e : J.dualMap (J.dualMap (F.chart.symm v)) = -(F.chart.symm v) := by
      rw [← F.imag,← F.imag,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
    rw [eq,eq,F.imag,F.imag,hs,e,map_neg,neg_neg]
  · intro u hu
    rw [eq,F.imag]
    apply mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hd)
    exact hp _ ((map_ne_zero_iff _ F.chart.symm.injective).mpr hu)

end Frame

end KS

end

end TruthMines.MixedRamification
