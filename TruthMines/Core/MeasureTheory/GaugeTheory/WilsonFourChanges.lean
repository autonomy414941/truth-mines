module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourEdges
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPlaquetteProbe

/-!
# Additivity of the four one-link changes after removing the central face

Everything outside the face is arbitrary. All occurrences are the
positive coordinate links of the actual periodic lattice.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open WilsonGradient WilsonCorner WilsonPolymer

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
variable {U V : GaugeConfig 2 L} {p q : Plaquette4D L}

def Outside (p : Plaquette4D L) (U V : GaugeConfig 2 L) : Prop :=
  ∀ e, ¬touches p e → V e = U e

def field (p : Plaquette4D L) (U : GaugeConfig 2 L) (i : Fin 4) (g : SUN 2) :=
  ∑ q ∈ otherFaces p (plaquetteEdge p i), u q (Function.update U (plaquetteEdge p i) g)

def logDensity (b : ℝ) (p : Plaquette4D L) (U : GaugeConfig 2 L) :=
  -wilsonAction b U - b * u p U

theorem logDensity_exp (b : ℝ) (p : Plaquette4D L) (U : GaugeConfig 2 L) :
    Real.exp (logDensity b p U) = boltzmannWeight b U * erase b p U := by
  rw [logDensity,sub_eq_add_neg,Real.exp_add]
  rfl

theorem Outside.single (hL : ∀ d, 3 ≤ L d) (hout : Outside p U V)
    {e : Link4D L} (he : touches p e) (hq : q ∈ otherFaces p e) :
    u q V = u q (Function.update U e (V e)) := by
  obtain ⟨hne,hq'⟩ := mem_otherFaces.mp hq
  apply congrArg SU2WilsonBessel.halfTrace
  apply plaquetteHolonomy_eq_of_edge_agreement
  intro i
  by_cases hi : plaquetteEdge q i = e
  · rw [hi,Function.update_self]
  · rw [Function.update_of_ne hi]
    exact hout _ fun ht => hi (shared hL hne ht ⟨i,rfl⟩ he hq')

theorem Outside.face (hL : ∀ d, 3 ≤ L d) (hout : Outside p U V)
    (hq : q ≠ p) :
    u q V - u q U = ∑ i : Fin 4,
      if q ∈ otherFaces p (plaquetteEdge p i) then
        u q (Function.update U (plaquetteEdge p i) (V (plaquetteEdge p i))) - u q U else 0 := by
  by_cases h : ∃ i, q ∈ otherFaces p (plaquetteEdge p i)
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left hi]
    · rw [Outside.single hL hout (e := plaquetteEdge p i) ⟨i,rfl⟩ hi]
    · intro j _ hj
      apply ite_eq_right
      intro hj'
      exact hj (edges_inj (fun d => by have := hL d; omega) p (shared hL hq
        ⟨j,rfl⟩ (mem_otherFaces.mp hj').2 ⟨i,rfl⟩ (mem_otherFaces.mp hi).2))
  · push Not at h
    have ha : plaquetteHolonomy V q = plaquetteHolonomy U q := by
      apply plaquetteHolonomy_eq_of_edge_agreement
      intro j
      apply hout
      rintro ⟨i,hi⟩
      exact h i (mem_otherFaces.mpr ⟨hq,j,hi.symm⟩)
    simp [h,u,ha]

theorem Outside.total (hL : ∀ d, 3 ≤ L d) (hout : Outside p U V) :
    (∑ q, u q V) - u p V - ((∑ q, u q U) - u p U) =
      ∑ i, (field p U i (V (plaquetteEdge p i)) - field p U i (U (plaquetteEdge p i))) := by
  rw [← Finset.sum_erase_eq_sub (f := (u · V)) (Finset.mem_univ p),
      ← Finset.sum_erase_eq_sub (f := (u · U)) (Finset.mem_univ p),
      ← Finset.sum_sub_distrib]
  calc
    _ = ∑ q ∈ Finset.univ.erase p, ∑ i : Fin 4,
          if q ∈ otherFaces p (plaquetteEdge p i) then
            u q (Function.update U (plaquetteEdge p i) (V (plaquetteEdge p i))) - u q U
          else 0 :=
      Finset.sum_congr rfl fun _ hq => Outside.face hL hout (Finset.mem_erase.mp hq).1
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have h : (Finset.univ.erase p).filter (fun q => q ∈ otherFaces p (plaquetteEdge p i)) =
          otherFaces p (plaquetteEdge p i) := by
        ext q
        simp [mem_otherFaces]
      rw [← Finset.sum_filter,h,Finset.sum_sub_distrib]
      simp [field]

theorem Outside.change (hL : ∀ d, 3 ≤ L d) (hout : Outside p U V) (b : ℝ) :
    logDensity b p V = logDensity b p U +
      ∑ i, (b * field p U i (V (plaquetteEdge p i)) -
        b * field p U i (U (plaquetteEdge p i))) := by
  have h := congrArg (b * ·) (Outside.total hL hout)
  simp only [logDensity,wilsonAction,Finset.sum_sub_distrib,Nat.cast_ofNat,
    ← Finset.mul_sum, u, SU2WilsonBessel.halfTrace] at h ⊢
  linarith only [h]

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
