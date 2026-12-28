module

public import TruthMines.Core.Complexity.SubexponentialSAT.SpanLayout
public import TruthMines.Core.Complexity.Sparsification.CNF
public import Mathlib.Data.List.Nodup

/-! Dense renaming of the actual native variable support, preserving
satisfiability and every clause width. Equality of token spans is
exactly equality of native names; the numerical label need not fit
in a bounded register. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin Computability Sparsification
open FiniteStackTM2.Structured.RegisterSlice

private theorem boolNat_injective : Function.Injective Bool.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all

theorem span_name_eq_iff (φ : CNF) (p q : LiteralSpan × Lit)
    (hp : p ∈ formulaSpans φ 0 0) (hq : q ∈ formulaSpans φ 0 0) :
    span ((encodeCNF φ).map tokenCode) p.1.start p.1.length =
      span ((encodeCNF φ).map tokenCode) q.1.start q.1.length ↔ p.2.var = q.2.var := by
  have h₁ := (formulaSpans_read φ [] [] 0 p hp).1
  have h₂ := (formulaSpans_read φ [] [] 0 q hq).1
  simp only [List.nil_append,List.append_nil] at h₁ h₂
  rw [h₁,h₂]
  constructor
  · intro h
    exact encodeNat_eq_iff_eq.mp ((List.map_injective_iff.mpr boolNat_injective) h)
  · rintro h
    rw [h]

def denseLiteral (reps : List ℕ) (l : Lit) : Lit :=
  ⟨reps.idxOf l.var,l.pos⟩

def denseFormula (reps : List ℕ) (φ : CNF) : CNF :=
  φ.map fun c => c.map (denseLiteral reps)

theorem denseFormula_width (reps : List ℕ) (φ : CNF) (k : ℕ)
    (h : ∀ c ∈ φ, c.length ≤ k) :
    ∀ c ∈ denseFormula reps φ, c.length ≤ k := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  simpa using h d hd

/-- Any list of representatives containing the native variable support
gives an equivalent densely named formula. No order or size of the
original labels is relevant. -/
theorem denseFormula_satisfiable (reps : List ℕ) (φ : CNF)
    (hrep : ∀ v ∈ usedVariables φ, v ∈ reps) :
    (denseFormula reps φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    use fun v => a (reps.idxOf v)
    rw [CNF.eval,List.all_eq_true] at ha ⊢
    intro c hc
    have hm : c.map (denseLiteral reps) ∈ denseFormula reps φ := List.mem_map.mpr ⟨c,hc,rfl⟩
    have h := ha _ hm
    rw [Clause.eval,List.any_eq_true] at h ⊢
    obtain ⟨l,hl,hval⟩ := h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact ⟨p,hp,hval⟩
  · rintro ⟨a,ha⟩
    let b : ℕ → Bool := fun i => a (reps[i]?.getD 0)
    use b
    rw [CNF.eval,List.all_eq_true] at ha ⊢
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    have he := ha d hd
    rw [Clause.eval,List.any_eq_true] at he ⊢
    obtain ⟨l,hl,hle⟩ := he
    refine ⟨denseLiteral reps l,List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
    have hm : l.var ∈ reps := hrep _ (var_mem_usedVariables hd hl)
    have hi := List.idxOf_lt_length_of_mem hm
    have hget : reps[reps.idxOf l.var]?.getD 0 = l.var := by
      rw [List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_idxOf hi]
    simpa [denseLiteral,Lit.eval,b,hget] using hle

/-- If each distinct native name appears exactly once among the
representatives, the new support is exactly the initial interval. -/
theorem denseFormula_support (reps : List ℕ) (φ : CNF)
    (hnd : reps.Nodup) (hrep : ∀ v, v ∈ reps ↔ v ∈ usedVariables φ) :
    usedVariables (denseFormula reps φ) = Finset.range reps.length := by
  ext v
  rw [Finset.mem_range,mem_usedVariables_iff]
  constructor
  · rintro ⟨c,hc,l,hl,rfl⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact List.idxOf_lt_length_of_mem ((hrep _).mpr (var_mem_usedVariables hd hp))
  · intro hv
    let w := reps[v]
    have hw : w ∈ usedVariables φ := (hrep _).mp (List.getElem_mem hv)
    obtain ⟨c,hc,l,hl,he⟩ := mem_usedVariables_iff.mp hw
    have hi : reps.idxOf l.var = v := by
      rw [he]
      exact hnd.idxOf_getElem v hv
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,_,List.mem_map.mpr ⟨l,hl,rfl⟩,hi⟩

theorem representatives_length (reps : List ℕ) (φ : CNF)
    (hnd : reps.Nodup) (hrep : ∀ v, v ∈ reps ↔ v ∈ usedVariables φ) :
    reps.length = (usedVariables φ).card := by
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simpa using hrep v

end TruthMines.Core.Complexity.SubexponentialSAT
