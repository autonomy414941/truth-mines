module

public import TruthMines.Results.FiveBody.FastPayment
public import TruthMines.Results.FiveBody.SlowVisit

/-!
# Slow visits with changes of the closest pair

Select a chart pointwise with priority for the original pair when tied.
No regularity of the selection is required.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

def Selected (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (t : ℝ)
    (r : Fin 3 ≃ Fin 3) :=
  (labeled q u (reorder p r)).Closest (labelMasses M hm (reorder p r)) t ∧
  ((labeled q u p).Closest (labelMasses M hm p) t → reorder p r = p) ∧ canonical r

def messenger (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (t : ℝ) :=
  (labeled q u p).momentum (labelMasses M hm p) t

def Narrow (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (t K H : ℝ) :=
  ∀ r, Selected hm p q u t r → 1+‖messenger hm (reorder p r) q u t‖ < H →
    ‖(labeled q u p).rotation (labelMasses M hm p) t‖ ≤ K/H

omit [Fintype ι] in
lemma same_order (p : Fin 5 ≃ ι) : reorder p (Equiv.refl _) = p := by
  ext i
  fin_cases i <;> rfl

namespace Passage

variable {K H : ℝ} {g : ℝ → ENNReal}

theorem slow (h : Passage hm p q u a b Q v U E) (hH : 0 < H) (hK : 0 ≤ K) (hc : c ∈ Icc a b)
    (m : Masses) (hm' : m = labelMasses M hm p) (X : System) (hX : X = labeled q u p)
    (hL : (b-a)*(88*m.outer.total/Q^3) ≤ K/H)
    (hi : HitsInterior X m Q c) (hsmall : Narrow hm p q u c K H)
    (hl : ∀ t ∈ Icc a b, ∀ r, Selected hm p q u t r →
      H ≤ 1+‖messenger hm (reorder p r) q u t‖ →
      (1+‖messenger hm (reorder p r) q u t‖)*‖X.rotation m t‖ ≤ K)
    (hin : ∀ t ∈ Icc a b, ∀ r, Selected hm p q u t r →
      ‖X.rotation m t‖ ≤ 2*K/H → 1 ≤ X.size m t → X.rate m t < 0 →
      ENNReal.ofReal (incomingWeight (messenger hm (reorder p r) q u t) ‖X.rotation m t‖ *
        (-X.rate m t)) ≤ g t)
    (hout : ∀ t ∈ Icc a b, ∀ r, Selected hm p q u t r →
      ‖X.rotation m t‖ ≤ 2*K/H → X.clearance₃ m t ≤ 2*Q →
      ∀ i, 0 < X.edgeRate m i t → ENNReal.ofReal (X.edgeRate m i t / Q) ≤ g t) :
    ENNReal.ofReal (1/(1+2*K)^3) ≤ ∫⁻ t in Icc a b, g t := by
  subst m X
  let m := labelMasses M hm p
  let X := labeled q u p
  have he (t : ℝ) : ∃ r, Selected hm p q u t r := choose_closest hm p q u t
  choose r hr using he
  let P (t : ℝ) := messenger hm (reorder p (r t)) q u t
  have hq := (h.isolated c hc).positive
  have hqc : 2*Q ≤ X.clearance₃ m c := by linarith [hi.2]
  refine slow_visit (p := P) (P := X.rotation m) (S := X.size m) (d := X.rate m)
    (Q := X.clearance₃ m) hc hH hK hq (fun t ht => (h.torque ht hc).trans hL)
    (hsmall _ (hr c)) (fun t ht => hl t ht _ (hr t)) h.size_deriv h.rate_cont
    h.entry hi.1 hqc (fun t ht => hin t ht _ (hr t)) ?_
  intro _
  obtain ⟨i,hi'⟩ := X.edge_at m a
  have hd (t) (ht : t ∈ Icc a b) := (h.newton t ht).edge_deriv
    (hq.trans_le (h.isolated t ht).gap) i
  exact ⟨X.edgeSize m i,X.edgeRate m i,hi',fun t _ => X.edge_lower m i t,
    fun t ht => (hd t ht).1,fun t ht => (hd t ht).2.continuousWithinAt,
    fun t ht hs' hq' => hout t ht _ (hr t) hs' hq' i⟩

end Passage
end TruthMines.FiveBody
