module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterTokens

/-! Exact compatibility between the raw binary input and the parser's
packed token codes, including malformed complete triples. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin

theorem tripleCode_injective : Function.Injective tripleCode := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> simp_all [tripleCode]

theorem tripleBits_flatMap_injective : Function.Injective (fun xs : List (Bool×Bool×Bool) => xs.flatMap tripleBits) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [tripleBits] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [tripleBits] at h
    | cons y ys =>
      rcases x with ⟨a,b,c⟩
      rcases y with ⟨d,e,f⟩
      simp only [List.flatMap_cons,tripleBits,List.cons_append,List.nil_append,List.cons.injEq] at h
      obtain ⟨rfl,rfl,rfl,h⟩ := h
      rw [ih h]

theorem tokenCodes_iff_raw (ts : List (Bool×Bool×Bool)) (φ : CNF) :
    (encodeCNF φ).map tokenCode=ts.map tripleCode ↔ encodeCNFBits φ=ts.flatMap tripleBits := by
  have he : ((encodeCNF φ).map tokenTriple).map tripleCode=(encodeCNF φ).map tokenCode := by simp [List.map_map]
  rw [← he]
  change ((encodeCNF φ).map tokenTriple).map tripleCode=ts.map tripleCode ↔
    encodeTokens (encodeCNF φ)=ts.flatMap tripleBits
  rw [encodeTokens_triples]
  constructor
  · intro h
    have hh := (List.map_injective_iff.mpr tripleCode_injective) h
    rw [hh]
  · intro h
    rw [tripleBits_flatMap_injective h]

theorem encoded_length_mod_three (φ : CNF) : (encodeCNFBits φ).length%3=0 := by
  change (encodeTokens (encodeCNF φ)).length%3=0
  rw [encodeTokens_triples,flatMap_triple_length]
  simp

end TruthMines.Core.Complexity.SubexponentialSAT
