module

public import TruthMines.Results.OddNearMdsPglCodes.Defs
public import TruthMines.Results.OddNearMdsPglCodes.InducedAndLucas
public import TruthMines.Results.OddNearMdsPglCodes.CodeOver9

/-!
# Main Theorems Resolving Problem 1(2) of Baek–Kim (`arXiv:2611.39596`)

This module collects the headline results settling Problem 1(2) (`prob:classify(2)`) of
Jae-Hyun Baek and Jon-Lark Kim, *A second infinite family of near-MDS codes holding 4-designs*
(`arXiv:2611.39596`):

1. `odd_pgl_invariant_dim_6_nearMds_unique`: over any finite field `F` of odd order, every
   `6`-dimensional near-MDS linear code on `PG(1, F)` invariant under a monomial `PGL(2, F)`-action
   inducing the natural Möbius action on `PG(1, F)` satisfies `|F| = 9` and is diagonally rescaling-
   equivalent (hence monomially equivalent) to `canonicalCode9 F`.
2. `exists_pgl_invariant_dim_6_nearMds_over_9`: whenever `|F| = 9`, `canonicalCode9 F` is
   indeed a `6`-dimensional near-MDS code invariant under a monomial `PGL(2, F)`-action inducing
   the natural Möbius action on `PG(1, F)`.
3. `odd_pgl_invariant_dim_6_nearMds_no_nontrivial_4_design`: for any odd finite field `F`, any
   such `6`-dimensional near-MDS code `C`, and any weight `wt : ℕ`, neither `weightShell C wt` nor
   `weightShell (dualCode C) wt` is a nontrivial `4`-design.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.OddNearMdsPglCodes

section HeadlineTheorems

variable {F : Type*} [Field F] [Fintype F]

private lemma card_ge_7_of_odd_dim_6_nearMds
    (hodd : Odd (Fintype.card F))
    {code : Submodule F (ProjLine F → F)}
    (hrank : Module.finrank F code = 6)
    (hnmds : IsNearMds code) :
    7 ≤ Fintype.card F := by
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨half, hhalf⟩ := hodd
  by_contra hlt
  have hcases : Fintype.card F = 3 ∨ Fintype.card F = 5 := by omega
  rcases hcases with h3 | h5
  · have hle : Module.finrank F code ≤ Fintype.card (ProjLine F) := by
      simpa [Module.finrank_pi_fintype] using Submodule.finrank_le code
    have hcardProj : Fintype.card (ProjLine F) = 4 := by simp [ProjLine, h3]
    omega
  · have hcardProj : Fintype.card (ProjLine F) = 6 := by simp [ProjLine, h5]
    have halmost : HasMinDist code 0 := by
      have h := hnmds.1
      unfold IsAlmostMds at h
      rwa [hcardProj, hrank, Nat.sub_self] at h
    obtain ⟨vec, _, hne, hwtZero⟩ := halmost.2
    have hpos : 0 < hammingWeight vec := hammingWeight_pos_iff.mpr hne
    omega

/-- **Uniqueness classification (Problem 1(2) of Baek–Kim)**: over any odd finite field `F`, every
`6`-dimensional near-MDS code on `PG(1, F)` invariant under a monomial `PGL(2, F)`-action inducing
its natural action on `PG(1, F)` has `|F| = 9` and is diagonally rescaling-equivalent to
`canonicalCode9 F`. -/
theorem odd_pgl_invariant_dim_6_nearMds_unique_aux
    (hodd : Odd (Fintype.card F))
    (action : PglMonomialAction F)
    (code : Submodule F (ProjLine F → F))
    (hinv : IsPglInvariant action code)
    (hrank : Module.finrank F code = 6)
    (hnmds : IsNearMds code) :
    Fintype.card F = 9 ∧ IsDiagRescaleEquiv code (canonicalCode9 F) := by
  have hge7 : 7 ≤ Fintype.card F := card_ge_7_of_odd_dim_6_nearMds hodd hrank hnmds
  exact odd_pgl_invariant_dim_6_classification hodd hge7 action code hinv hrank

/-- Monomial-equivalence corollary of `odd_pgl_invariant_dim_6_nearMds_unique`. -/
theorem odd_pgl_invariant_dim_6_nearMds_unique_monomial_aux
    (hodd : Odd (Fintype.card F))
    (action : PglMonomialAction F)
    (code : Submodule F (ProjLine F → F))
    (hinv : IsPglInvariant action code)
    (hrank : Module.finrank F code = 6)
    (hnmds : IsNearMds code) :
    Fintype.card F = 9 ∧ IsMonomialEquiv code (canonicalCode9 F) := by
  obtain ⟨hcard, hdiag⟩ := odd_pgl_invariant_dim_6_nearMds_unique_aux hodd action code hinv hrank hnmds
  exact ⟨hcard, isDiagRescaleEquiv_imp_isMonomialEquiv hdiag⟩

/-- **Existence over `𝔽_9`**: whenever `|F| = 9`, `canonicalCode9 F` is a `6`-dimensional
near-MDS code invariant under a monomial `PGL(2, F)`-action inducing the natural action on
`PG(1, F)`. -/
theorem exists_pgl_invariant_dim_6_nearMds_over_9_aux
    (hcard : Fintype.card F = 9) :
    Module.finrank F (canonicalCode9 F) = 6 ∧
    IsNearMds (canonicalCode9 F) ∧
    ∃ action : PglMonomialAction F, IsPglInvariant action (canonicalCode9 F) :=
  ⟨finrank_canonicalCode9 hcard,
   isNearMds_canonicalCode9 hcard,
   ⟨canonicalPglAction9 hcard, isPglInvariant_canonicalCode9 hcard⟩⟩

/-- **Absence of nontrivial `4`-designs (Problem 1(2) of Baek–Kim)**: for any odd finite field `F`,
any monomial `PGL(2, F)`-action inducing the natural action on `PG(1, F)`, any invariant
`6`-dimensional near-MDS code `code`, and any weight `wt : ℕ`, neither `weightShell code wt` nor
`weightShell (dualCode code) wt` is a nontrivial `4`-design. -/
theorem odd_pgl_invariant_dim_6_nearMds_no_nontrivial_4_design_aux
    (hodd : Odd (Fintype.card F))
    (action : PglMonomialAction F)
    (code : Submodule F (ProjLine F → F))
    (hinv : IsPglInvariant action code)
    (hrank : Module.finrank F code = 6)
    (hnmds : IsNearMds code)
    (wt : ℕ) :
    ¬ IsNontrivialTDesign 4 wt (weightShell code wt) ∧
    ¬ IsNontrivialTDesign 4 wt (weightShell (dualCode code) wt) := by
  obtain ⟨hcard, hequiv⟩ := odd_pgl_invariant_dim_6_nearMds_unique_aux hodd action code hinv hrank hnmds
  have hprimalShell : weightShell code wt = weightShell (canonicalCode9 F) wt :=
    isDiagRescaleEquiv_weightShell hequiv wt
  have hdualShell : weightShell (dualCode code) wt = weightShell (dualCode (canonicalCode9 F)) wt :=
    isDiagRescaleEquiv_weightShell (isDiagRescaleEquiv_dualCode hequiv) wt
  rw [hprimalShell, hdualShell]
  exact ⟨canonicalCode9_no_nontrivial_4_design hcard wt,
    dualCode_canonicalCode9_no_nontrivial_4_design hcard wt⟩

end HeadlineTheorems

end TruthMines.Results.OddNearMdsPglCodes
