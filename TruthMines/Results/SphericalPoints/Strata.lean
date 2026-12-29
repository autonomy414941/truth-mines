module

public import TruthMines.Results.SphericalPoints.Entries

/-!
# An exact bijection for each residual coefficient label
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory.ABC.Effective
open TruthMines.Core.NumberTheory.Campana (Form identify)
open scoped Classical

noncomputable section

namespace SphericalPoints

variable {s : Signature} {f : Form} {x : Slot → ℤ} {B : ℝ} {t : RawTriple}

lemma decode_solution (ht : t ∈ stratum s B f) :
    rootsOf s t ∈ solutions s (eqn f) B := by
  refine mem_solutions.mpr ((solution_iff (B := B) s f (roots_pos s t)).mpr ?_)
  rw [decode ht]
  obtain ⟨hg,hB⟩ := mem_triples.mp (mem_stratum.mp ht).1
  exact ⟨hg.1,hB⟩

lemma encode_identity (hr : Reduced s f) (hx : ∀ i, 0 < x i) :
    label s (encode s f x) = f ∧ rootsOf s (encode s f x) = x := by
  have hp (i) : 0 < (x i).toNat := by have := hx i; omega
  obtain ⟨ha,ha'⟩ := identify (s.ppos .a) f.ha (hp .a) hr.1
  obtain ⟨hb,hb'⟩ := identify (s.ppos .b) f.hb (hp .b) hr.2.1
  obtain ⟨hc,hc'⟩ := identify (s.ppos .c) f.hc (hp .c) hr.2.2
  constructor
  · simp only [label,encode,ha,hb,hc]
  · funext i
    cases i <;> simp only [rootsOf,vec,encode,ha',hb',hc',Int.toNat_of_nonneg (hx _).le]

lemma encode_mem (hr : Reduced s f) (h : x ∈ solutions s (eqn f) B) :
    encode s f x ∈ stratum s B f := by
  have hh := mem_solutions.mp h
  obtain ⟨ha,hb⟩ := (solution_iff s f hh.pos).mp hh
  exact mem_stratum.mpr ⟨mem_triples.mpr ⟨⟨ha,hr.1.full f.ha _,hr.2.1.full f.hb _,
    hr.2.2.full f.hc _⟩,hb⟩,(encode_identity hr hh.pos).1⟩

theorem stratum_card (hr : Reduced s f) (B : ℝ) :
    #(stratum s B f) = #(solutions s (eqn f) B) := by
  refine card_bij (fun t _ => rootsOf s t) (fun _ h => decode_solution h) ?_ ?_
  · intro t ht u hu he
    exact (decode ht).symm.trans ((congrArg (encode s f) he).trans (decode hu))
  · intro x hx
    exact ⟨_,encode_mem hr hx,(encode_identity hr (mem_solutions.mp hx).pos).2⟩

lemma stratum_empty (h : ¬Reduced s f) (B : ℝ) : stratum s B f = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  exact h ((mem_stratum.mp ht).2 ▸ label_reduced s t)

def coefficient (s : Signature) (f : Form) :=
  if Reduced s f then leading s (eqn f) else 0

lemma coefficient_nonneg (s : Signature) (f : Form) : 0 ≤ coefficient s f := by
  unfold coefficient
  split
  · exact leading_nonneg ..
  · exact le_rfl

lemma coefficient_pos (ht : t ∈ s.points B) : 0 < coefficient s (label s t) := by
  rw [coefficient,ite_eq_left (label_reduced s t)]
  exact leading_pos ⟨_,decode_solution (mem_stratum.mpr ⟨ht,rfl⟩)⟩

lemma weight_eq (f : Form) : (eqn f).W = 2 + f.weight := by
  have he : (univ : Finset Slot) = {.a,.b,.c} := rfl
  simp [Equation.W,Equation.charge,eqn,he,vec,Form.weight,mul_assoc]

end SphericalPoints
