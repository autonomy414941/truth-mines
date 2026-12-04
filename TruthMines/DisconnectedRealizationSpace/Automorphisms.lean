import TruthMines.DisconnectedRealizationSpace.Disconnected

/-!
# Triviality of the Signed Automorphism Group and Disconnectedness of the Relabeling Quotient

This module proves in the Lean kernel (without `native_decide`) that even the unoriented
collinearity structure of `chi12` has no nontrivial automorphism (`π = 1`), and consequently its
signed automorphism group is trivial (`π = 1 ∧ ε = 1`). It follows that the relabeling quotient
`RelabelingQuotient chi12` is homeomorphic to `RealizationSpace chi12`, so the relabeling quotient
is also disconnected and admits no continuous path between the classes of `matX1` and `matX2`.
-/

namespace TruthMines.DisconnectedRealizationSpace

/-! ### Collinearity-degree invariant and unique-collinear propagation -/

/-- Number of ordered pairs `(j, k)` in `Fin 12 × Fin 12` for which `chi12 i j k = 0`. -/
def zeroOrdDeg (i : Fin 12) : ℕ :=
  ∑ j : Fin 12, ∑ k : Fin 12, if chi12 i j k = 0 then 1 else 0

private def expectedZeroOrdDeg : Fin 12 → ℕ
  | ⟨0, _⟩  => 44
  | ⟨1, _⟩  => 44
  | ⟨2, _⟩  => 42
  | ⟨3, _⟩  => 44
  | ⟨4, _⟩  => 46
  | ⟨5, _⟩  => 44
  | ⟨6, _⟩  => 40
  | ⟨7, _⟩  => 40
  | ⟨8, _⟩  => 44
  | ⟨9, _⟩  => 40
  | ⟨10, _⟩ => 38
  | ⟨11, _⟩ => 38

private lemma zeroOrdDeg_eq_expected : ∀ i : Fin 12, zeroOrdDeg i = expectedZeroOrdDeg i := by
  decide

private lemma zeroOrdDeg_invariant {π : Equiv.Perm (Fin 12)}
    (h0 : ∀ i j k : Fin 12, chi12 (π i) (π j) (π k) = 0 ↔ chi12 i j k = 0) (i : Fin 12) :
    zeroOrdDeg (π i) = zeroOrdDeg i := by
  unfold zeroOrdDeg
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [h0 i j k]

private lemma fix_unique_collinear {π : Equiv.Perm (Fin 12)}
    (h0 : ∀ i j k : Fin 12, chi12 (π i) (π j) (π k) = 0 ↔ chi12 i j k = 0)
    {a b c : Fin 12} (hca : c ≠ a) (hcb : c ≠ b) (hzero : chi12 a b c = 0)
    (huniq : ∀ x : Fin 12, x ≠ a → x ≠ b → chi12 a b x = 0 → x = c)
    (ha : π a = a) (hb : π b = b) :
    π c = c := by
  apply huniq (π c)
  · intro h; exact hca (π.injective (h.trans ha.symm))
  · intro h; exact hcb (π.injective (h.trans hb.symm))
  · rw [← ha, ← hb]
    exact (h0 a b c).mpr hzero

/-- Every bijection of `Fin 12` preserving the zero brackets (collinear triples) of `chi12` is the
identity permutation. -/
theorem unoriented_automorphism_trivial (π : Equiv.Perm (Fin 12))
    (h0 : ∀ i j k : Fin 12, chi12 (π i) (π j) (π k) = 0 ↔ chi12 i j k = 0) :
    π = 1 := by
  -- Point 4 (1-based 5) is the unique point of degree 46; point 2 (1-based 3) is unique of degree 42
  have h4 : π 4 = 4 := by
    have hdeg := zeroOrdDeg_invariant h0 4
    rw [zeroOrdDeg_eq_expected, zeroOrdDeg_eq_expected] at hdeg
    have huniq : ∀ x : Fin 12, expectedZeroOrdDeg x = 46 → x = 4 := by decide
    exact huniq (π 4) hdeg
  have h2 : π 2 = 2 := by
    have hdeg := zeroOrdDeg_invariant h0 2
    rw [zeroOrdDeg_eq_expected, zeroOrdDeg_eq_expected] at hdeg
    have huniq : ∀ x : Fin 12, expectedZeroOrdDeg x = 42 → x = 2 := by decide
    exact huniq (π 2) hdeg
  -- Points 10 and 11 (1-based 11 and 12) are the only points of degree 38; only 10 is collinear with 4
  have h10_or : π 10 = 10 ∨ π 10 = 11 := by
    have hdeg := zeroOrdDeg_invariant h0 10
    rw [zeroOrdDeg_eq_expected, zeroOrdDeg_eq_expected] at hdeg
    have hpair : ∀ x : Fin 12, expectedZeroOrdDeg x = 38 → x = 10 ∨ x = 11 := by decide
    exact hpair (π 10) hdeg
  have h10 : π 10 = 10 := by
    rcases h10_or with h | h
    · exact h
    · exfalso
      have hcol : chi12 (π 4) (π 10) (π 3) = 0 := (h0 4 10 3).mpr (by decide)
      rw [h4, h] at hcol
      have hne4 : π 3 ≠ 4 := fun heq ↦ absurd (π.injective (heq.trans h4.symm)) (by decide)
      have hne11 : π 3 ≠ 11 := fun heq ↦ absurd (π.injective (heq.trans h.symm)) (by decide)
      have hno : ∀ x : Fin 12, x ≠ 4 → x ≠ 11 → chi12 4 11 x ≠ 0 := by decide
      exact hno (π 3) hne4 hne11 hcol
  have h11 : π 11 = 11 := by
    have hdeg := zeroOrdDeg_invariant h0 11
    rw [zeroOrdDeg_eq_expected, zeroOrdDeg_eq_expected] at hdeg
    have hpair : ∀ x : Fin 12, expectedZeroOrdDeg x = 38 → x = 10 ∨ x = 11 := by decide
    rcases hpair (π 11) hdeg with h | h
    · exact absurd (π.injective (h.trans h10.symm)) (by decide)
    · exact h
  -- Propagate fixed points along unique 3-point lines
  have h7 : π 7 = 7 :=
    fix_unique_collinear h0 (by decide) (by decide) (by decide) (by decide) h2 h4
  have h3 : π 3 = 3 :=
    fix_unique_collinear h0 (by decide) (by decide) (by decide) (by decide) h4 h10
  have h0_pt : π 0 = 0 :=
    fix_unique_collinear h0 (by decide) (by decide) (by decide) (by decide) h3 h7
  have h6 : π 6 = 6 :=
    fix_unique_collinear h0 (by decide) (by decide) (by decide) (by decide) h0_pt h2
  have h1 : π 1 = 1 :=
    fix_unique_collinear h0 (by decide) (by decide) (by decide) (by decide) h3 h6
  have h8 : π 8 = 8 :=
    fix_unique_collinear h0 (by decide) (by decide) (by decide) (by decide) h1 h2
  have h9 : π 9 = 9 :=
    fix_unique_collinear h0 (by decide) (by decide) (by decide) (by decide) h2 h3
  have h5 : π 5 = 5 :=
    fix_unique_collinear h0 (by decide) (by decide) (by decide) (by decide) h8 h10
  refine Equiv.ext fun i ↦ ?_
  fin_cases i
  · exact h0_pt
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11

/-- The signed automorphism group of `chi12` is trivial: every `(π, ε)` preserving `chi12` up to
global sign satisfies `π = 1 ∧ ε = 1`. -/
theorem signed_automorphism_trivial (π : Equiv.Perm (Fin 12)) (ε : ℤ)
    (haut : IsSignedAutomorphism chi12 π ε) :
    π = 1 ∧ ε = 1 := by
  rcases haut with ⟨hε, hpres⟩
  have h0 : ∀ i j k : Fin 12, chi12 (π i) (π j) (π k) = 0 ↔ chi12 i j k = 0 := by
    intro i j k
    rw [hpres i j k]
    rcases hε with rfl | rfl <;> simp
  have hπ : π = 1 := unoriented_automorphism_trivial π h0
  have hε1 : ε = 1 := by
    have h012 := hpres 0 1 2
    rw [hπ] at h012
    simp only [Equiv.Perm.coe_one, id_eq, chi12_012, mul_one] at h012
    exact h012.symm
  exact ⟨hπ, hε1⟩

/-! ### Homeomorphism and disconnectedness of the relabeling quotient -/

/-- Class of `matX1` in `RelabelingQuotient chi12`. -/
def relabelClassX1 : RelabelingQuotient chi12 :=
  Quotient.mk (relabelOrbitSetoid chi12) classX1

/-- Class of `matX2` in `RelabelingQuotient chi12`. -/
def relabelClassX2 : RelabelingQuotient chi12 :=
  Quotient.mk (relabelOrbitSetoid chi12) classX2

/-- Because `chi12` has trivial signed automorphism group, the relabeling quotient
`RelabelingQuotient chi12` is canonically homeomorphic to `RealizationSpace chi12`. -/
def relabelingQuotientHomeomorph :
    RelabelingQuotient chi12 ≃ₜ RealizationSpace chi12 where
  toFun :=
    Quotient.lift id (by
      intro x y h
      rcases h with ⟨π, ε, haut, rfl⟩
      obtain ⟨rfl, rfl⟩ := signed_automorphism_trivial π ε haut
      refine Quotient.inductionOn x fun X ↦ ?_
      apply Quotient.sound
      change ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
        A * X.1 = X.1.submatrix id (1 : Equiv.Perm (Fin 12))
      exact ⟨1, by simp, by rw [Matrix.one_mul]; ext r c; simp [Matrix.submatrix_apply]⟩)
  invFun := Quotient.mk (relabelOrbitSetoid chi12)
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.quotient_lift _
  continuous_invFun := continuous_quotient_mk'

/-- The relabeling quotient of `RealizationSpace chi12` is disconnected, separates the relabeling
classes of `matX1` and `matX2` into distinct connected components, and admits no continuous path
joining them. -/
theorem relabelingQuotient_disconnected :
    ¬ IsPreconnected (Set.univ : Set (RelabelingQuotient chi12)) ∧
    ¬ IsConnected (Set.univ : Set (RelabelingQuotient chi12)) ∧
    ¬ ConnectedSpace (RelabelingQuotient chi12) ∧
    connectedComponent relabelClassX1 ≠ connectedComponent relabelClassX2 ∧
    ¬ Joined relabelClassX1 relabelClassX2 ∧
    IsEmpty (Path relabelClassX1 relabelClassX2) := by
  let f : RelabelingQuotient chi12 → ℝ := fun q ↦ sepOnSpace (relabelingQuotientHomeomorph q)
  have hf : Continuous f := continuous_sepOnSpace.comp relabelingQuotientHomeomorph.continuous
  have h0 : ∀ q, f q ≠ 0 := fun q ↦ sepOnSpace_ne_zero _
  have h1 : f relabelClassX1 = 1 / 2 := sepOnSpace_classX1
  have h2 : f relabelClassX2 = -1 / 2 := sepOnSpace_classX2
  exact disconnected_of_sep f hf h0 (by rw [h1]; norm_num) (by rw [h2]; norm_num)

end TruthMines.DisconnectedRealizationSpace
