module

public import TruthMines.FregeLowerBounds.Certificate
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The defect-rank form of the certificate

Let `x i` be elements of a ring. Their *defects* are the commutators `x i * x j - x j * x i` and
the idempotence errors `x i * x i - x i`. `DefectSum x K a` says that `a` is a sum of at most `K`
terms `p * g * q` with `g` a defect and `p`, `q` arbitrary.

* `defectSum_comm_arith`, `defectSum_idem_arith`: arithmetized formulas over `{→, ¬}` commute and
  are idempotent up to defect sums whose length is the product of the sizes.
* `defectSum_of_clash`, `ClashSum.defectSum`: the polynomial of a clash record, and hence every
  sum of clash polynomials, is a defect sum with polynomially many terms. The cofactors are no
  longer restricted, so the formulas of the Prover have disappeared from the statement.
* `rank_le_of_defectSum`: for square matrices over a field whose defects have rank at most `r`,
  a defect sum with `K` terms has rank at most `K * r`.
* `forall_not_polynomiallyBounded_of_defect_rank`: hence the open problem over `{→, ¬}` follows
  from matrices that commute and are idempotent up to rank `r` at which `1 - v τ` has rank more
  than a polynomial times `r`.

This is an interface and not a lower bound. No such matrices are known, and the easy candidates
fail (these remarks are not formalized here). If the `x i` are perturbations of rank `ρ` of
commuting idempotent matrices, then `1 - v τ` has rank at most `ρ` times the number of variable
occurrences of `τ`. For commuting diagonal `x i` and one further matrix `M`, the bound
`defectSum_comm_of_var` is Razborov's rank bound for formula size; the rank of the commutator of
`M` with a diagonal idempotent is a submodular measure, so it is at most linear in the number of
variables for every Boolean function, and `M` is then a diagonal matrix plus a matrix of small
rank.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {R : Type*} [Ring R]

/-! ## Defect sums -/

/-- The defects of a family of ring elements: its commutators and idempotence errors. -/
inductive IsDefect (x : ℕ → R) : R → Prop
  | comm (i j : ℕ) : IsDefect x (x i * x j - x j * x i)
  | idem (i : ℕ) : IsDefect x (x i * x i - x i)

/-- `DefectSum x K a`: the element `a` is a sum of at most `K` terms `p * g * q`, where `g` is a
defect of `x` and `p`, `q` are arbitrary. -/
inductive DefectSum (x : ℕ → R) : ℕ → R → Prop
  | zero (K : ℕ) : DefectSum x K 0
  | cons {K : ℕ} {a : R} (p g q : R) (hg : IsDefect x g) (h : DefectSum x K a) :
      DefectSum x (K + 1) (p * g * q + a)

namespace DefectSum

variable {x : ℕ → R} {K K₁ K₂ : ℕ} {a b : R}

theorem congr {K' : ℕ} {a' : R} (h : DefectSum x K a) (hK : K = K') (ha : a = a') :
    DefectSum x K' a' := hK ▸ ha ▸ h

theorem mono (h : DefectSum x K a) {K' : ℕ} (hK : K ≤ K') : DefectSum x K' a := by
  induction h generalizing K' with
  | zero K => exact zero K'
  | cons p g q hg h ih =>
    obtain ⟨K'', rfl⟩ : ∃ K'', K' = K'' + 1 := ⟨K' - 1, by omega⟩
    exact cons p g q hg (ih (by omega))

theorem of_defect {g : R} (hg : IsDefect x g) : DefectSum x 1 g :=
  (cons 1 g 1 hg (zero 0)).congr rfl (by simp)

theorem add (ha : DefectSum x K₁ a) (hb : DefectSum x K₂ b) :
    DefectSum x (K₁ + K₂) (a + b) := by
  induction ha with
  | zero K => exact (hb.mono (Nat.le_add_left _ _)).congr rfl (zero_add b).symm
  | cons p g q hg h ih => exact (cons p g q hg ih).congr (by omega) (add_assoc _ _ _).symm

theorem mul_left (c : R) (h : DefectSum x K a) : DefectSum x K (c * a) := by
  induction h with
  | zero K => exact (zero K).congr rfl (mul_zero c).symm
  | cons p g q hg h ih => exact (cons (c * p) g q hg ih).congr rfl (by noncomm_ring)

theorem mul_right (c : R) (h : DefectSum x K a) : DefectSum x K (a * c) := by
  induction h with
  | zero K => exact (zero K).congr rfl (zero_mul c).symm
  | cons p g q hg h ih => exact (cons p g (q * c) hg ih).congr rfl (by noncomm_ring)

theorem neg (h : DefectSum x K a) : DefectSum x K (-a) :=
  (h.mul_left (-1)).congr rfl (by simp)

theorem sub (ha : DefectSum x K₁ a) (hb : DefectSum x K₂ b) :
    DefectSum x (K₁ + K₂) (a - b) :=
  (ha.add hb.neg).congr rfl (sub_eq_add_neg a b).symm

end DefectSum

/-! ## Arithmetized formulas commute and are idempotent up to defects -/

section Arith

variable (x : ℕ → R)

/-- An element that commutes with every variable up to `k` defect terms commutes with the
arithmetization of `ψ` up to `ψ.size * k` defect terms. -/
theorem defectSum_comm_of_var {f : R} {k : ℕ}
    (hf : ∀ i, DefectSum x k (x i * f - f * x i)) (ψ : PF) :
    DefectSum x (ψ.size * k) (ψ.arith x * f - f * ψ.arith x) := by
  refine PF.ind
    (motive := fun ψ => DefectSum x (ψ.size * k) (ψ.arith x * f - f * ψ.arith x)) ?_ ?_ ?_ ψ
  · intro n
    exact (hf n).congr (by simp [Formula.size]) rfl
  · intro A C ihA ihC
    have h := (ihA.mul_right (C.arith x - 1)).add (ihC.mul_left (A.arith x))
    refine (h.mono ?_).congr rfl ?_
    · rw [size_imp, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · rw [arith_imp]
      noncomm_ring
  · intro A ih
    refine (ih.neg.mono ?_).congr rfl ?_
    · rw [size_neg]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · rw [arith_neg]
      noncomm_ring

/-- A variable commutes with an arithmetized formula up to `ψ.size` defect terms. -/
theorem defectSum_comm_var (ψ : PF) (i : ℕ) :
    DefectSum x ψ.size (x i * ψ.arith x - ψ.arith x * x i) := by
  have h := defectSum_comm_of_var x (f := x i) (k := 1)
    (fun j => DefectSum.of_defect (IsDefect.comm j i)) ψ
  exact h.neg.congr (mul_one _) (by noncomm_ring)

/-- Two arithmetized formulas commute up to `ψ.size * φ.size` defect terms. -/
theorem defectSum_comm_arith (ψ φ : PF) :
    DefectSum x (ψ.size * φ.size) (ψ.arith x * φ.arith x - φ.arith x * ψ.arith x) :=
  defectSum_comm_of_var x (fun i => defectSum_comm_var x φ i) ψ

/-- An arithmetized formula is idempotent up to `ψ.size * ψ.size` defect terms. -/
theorem defectSum_idem_arith (ψ : PF) :
    DefectSum x (ψ.size * ψ.size) (ψ.arith x * ψ.arith x - ψ.arith x) := by
  refine PF.ind
    (motive := fun ψ => DefectSum x (ψ.size * ψ.size) (ψ.arith x * ψ.arith x - ψ.arith x))
    ?_ ?_ ?_ ψ
  · intro n
    exact (DefectSum.of_defect (IsDefect.idem n)).congr (by simp [Formula.size]) rfl
  · intro A C ihA ihC
    have hΓ := defectSum_comm_arith x A C
    have h := ((ihA.mul_right (1 - C.arith x)).add
      (ihC.mul_left (A.arith x * A.arith x))).add
      ((hΓ.mul_right (1 - C.arith x)).mul_left (A.arith x))
    refine (h.mono ?_).congr rfl ?_
    · rw [size_imp]
      generalize A.size = p
      generalize C.size = q
      nlinarith [Nat.zero_le (p * q), Nat.zero_le p, Nat.zero_le q]
    · rw [arith_imp]
      noncomm_ring
  · intro A ih
    refine (ih.mono ?_).congr rfl ?_
    · rw [size_neg]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    · rw [arith_neg]
      noncomm_ring

/-! ## Clash records are defect sums -/

theorem recPoly_cons_mk {B : Basis} (v : Formula B → R) (C : Formula B) (b : Bool)
    (ρ : Record B) : recPoly v ((C, b) :: ρ) = ind (v C) b * recPoly v ρ :=
  recPoly_cons v (C, b) ρ

/-- An arithmetized formula commutes with the polynomial of a record up to defects. -/
theorem defectSum_comm_recPoly (ψ : PF) {s : ℕ} (m : Record inBasis)
    (hm : ∀ p ∈ m, p.1.size ≤ s) :
    DefectSum x (m.length * (ψ.size * s))
      (ψ.arith x * recPoly (Formula.arith x) m - recPoly (Formula.arith x) m * ψ.arith x) := by
  induction m with
  | nil => exact (DefectSum.zero _).congr rfl (by simp)
  | cons p m ih =>
    obtain ⟨C, b⟩ := p
    have hC : C.size ≤ s := hm (C, b) (List.mem_cons.2 (Or.inl rfl))
    have ih' := ih (fun p hp => hm p (List.mem_cons_of_mem _ hp))
    have hcomm : DefectSum x (ψ.size * s)
        (ψ.arith x * ind (C.arith x) b - ind (C.arith x) b * ψ.arith x) := by
      have h := (defectSum_comm_arith x ψ C).mono (Nat.mul_le_mul_left _ hC)
      cases b
      · exact h.neg.congr rfl (by rw [ind_false]; noncomm_ring)
      · exact h.congr rfl (by rw [ind_true])
    refine ((hcomm.mul_right (recPoly (Formula.arith x) m)).add
      (ih'.mul_left (ind (C.arith x) b))).congr ?_ ?_
    · rw [List.length_cons]
      ring
    · rw [recPoly_cons_mk]
      noncomm_ring

/-- A clash record contains a formula with both labels, in one of the two orders. -/
theorem Clash.exists_append {B : Basis} {ρ : Record B} (h : Clash ρ) :
    ∃ (A : Formula B) (ρ₁ ρ₂ ρ₃ : Record B),
      ρ = ρ₁ ++ (A, true) :: (ρ₂ ++ (A, false) :: ρ₃) ∨
        ρ = ρ₁ ++ (A, false) :: (ρ₂ ++ (A, true) :: ρ₃) := by
  obtain ⟨A, h1, h0⟩ := h
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h1
  have h0' : (A, false) ∈ l₁ ∨ (A, false) ∈ l₂ := by
    simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at h0
    tauto
  rcases h0' with h | h
  · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem h
    exact ⟨A, m₁, m₂, l₂, Or.inr (by simp)⟩
  · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem h
    exact ⟨A, l₁, m₁, m₂, Or.inl rfl⟩

/-- The polynomial of a clash record with `ℓ` entries of size at most `s` is a defect sum with at
most `(ℓ + 1) * s ^ 2` terms. -/
theorem defectSum_of_clash {s : ℕ} {ρ : Record inBasis} (hc : Clash ρ)
    (hρ : ∀ p ∈ ρ, p.1.size ≤ s) :
    DefectSum x ((ρ.length + 1) * (s * s)) (recPoly (Formula.arith x) ρ) := by
  obtain ⟨A, ρ₁, ρ₂, ρ₃, rfl | rfl⟩ := hc.exists_append
  · have hA : A.size ≤ s := hρ (A, true) (by simp)
    have h₂ : ∀ p ∈ ρ₂, p.1.size ≤ s := fun p hp => hρ p (by simp [hp])
    have hI := (defectSum_idem_arith x A).mono (Nat.mul_le_mul hA hA)
    have hΓ := (defectSum_comm_recPoly x A ρ₂ h₂).mono
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA))
    have h := ((hI.mul_left (recPoly (Formula.arith x) ρ₂)).mul_right
      (recPoly (Formula.arith x) ρ₃)).neg.add
      (hΓ.mul_right ((1 - A.arith x) * recPoly (Formula.arith x) ρ₃))
    refine ((h.mul_left (recPoly (Formula.arith x) ρ₁)).mono ?_).congr rfl ?_
    · have hlen : ρ₂.length + 1 ≤
          (ρ₁ ++ (A, true) :: (ρ₂ ++ (A, false) :: ρ₃)).length + 1 := by
        simp only [List.length_append, List.length_cons]
        omega
      calc s * s + ρ₂.length * (s * s) = (ρ₂.length + 1) * (s * s) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hlen
    · simp only [recPoly_append, recPoly_cons_mk, ind_true, ind_false]
      noncomm_ring
  · have hA : A.size ≤ s := hρ (A, false) (by simp)
    have h₂ : ∀ p ∈ ρ₂, p.1.size ≤ s := fun p hp => hρ p (by simp [hp])
    have hI := (defectSum_idem_arith x A).mono (Nat.mul_le_mul hA hA)
    have hΓ := (defectSum_comm_recPoly x A ρ₂ h₂).mono
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA))
    have h := ((hI.mul_left (recPoly (Formula.arith x) ρ₂)).mul_right
      (recPoly (Formula.arith x) ρ₃)).neg.add
      (hΓ.mul_right (A.arith x * recPoly (Formula.arith x) ρ₃)).neg
    refine ((h.mul_left (recPoly (Formula.arith x) ρ₁)).mono ?_).congr rfl ?_
    · have hlen : ρ₂.length + 1 ≤
          (ρ₁ ++ (A, false) :: (ρ₂ ++ (A, true) :: ρ₃)).length + 1 := by
        simp only [List.length_append, List.length_cons]
        omega
      calc s * s + ρ₂.length * (s * s) = (ρ₂.length + 1) * (s * s) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hlen
    · simp only [recPoly_append, recPoly_cons_mk, ind_true, ind_false]
      noncomm_ring

/-- A sum of clash polynomials is a defect sum with polynomially many terms. -/
theorem ClashSum.defectSum {s ℓ N : ℕ} {a : R}
    (h : ClashSum (B := inBasis) (Formula.arith x) s ℓ N a) :
    DefectSum x (N * ((ℓ + 1) * (s * s))) a := by
  obtain ⟨L, hN, hL, rfl⟩ := h
  refine DefectSum.mono ?_ (Nat.mul_le_mul_right _ hN)
  clear hN
  induction L with
  | nil => exact (DefectSum.zero _).congr rfl (by simp)
  | cons σ L ih =>
    obtain ⟨hc, hℓ, hs⟩ := hL σ (List.mem_cons.2 (Or.inl rfl))
    have h₁ := (defectSum_of_clash x hc hs).mono
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hℓ 1))
    have h₂ := ih (fun τ hτ => hL τ (List.mem_cons_of_mem _ hτ))
    exact (h₁.add h₂).congr (by rw [List.length_cons]; ring) (by simp)

end Arith

/-! ## Matrices -/

section Rank

variable {𝕜 : Type*} [Field 𝕜] {d : ℕ}

/-- The rank of square matrices over a field is subadditive. -/
theorem matrix_rank_add_le (A C : Matrix (Fin d) (Fin d) 𝕜) :
    (A + C).rank ≤ A.rank + C.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- If every defect of a family of square matrices has rank at most `r`, then a defect sum with
`K` terms has rank at most `K * r`. -/
theorem rank_le_of_defectSum {X : ℕ → Matrix (Fin d) (Fin d) 𝕜} {r K : ℕ}
    {a : Matrix (Fin d) (Fin d) 𝕜} (hX : ∀ g, IsDefect X g → g.rank ≤ r)
    (h : DefectSum X K a) : a.rank ≤ K * r := by
  induction h with
  | zero K => simp [Matrix.rank_zero]
  | @cons K a p g q hg h ih =>
    have h₁ : (p * g * q).rank ≤ r :=
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans (hX g hg)
    calc (p * g * q + a).rank ≤ (p * g * q).rank + a.rank := matrix_rank_add_le _ _
      _ ≤ r + K * r := Nat.add_le_add h₁ ih
      _ = (K + 1) * r := by ring

end Rank

/-- **The defect-rank criterion.** Suppose that for every `k` there are a tautology `τ` over
`{→, ¬}` and square matrices `X i` over a field, all of whose commutators and idempotence errors
have rank at most `r`, such that the rank of `1 - v τ` at `X` exceeds `r` times a fixed
polynomial in the size of `τ`. Then no Frege system over `{→, ¬}` is polynomially bounded. -/
theorem forall_not_polynomiallyBounded_of_defect_rank
    (h : ∀ k : ℕ, ∃ τ : PF, τ.Tautology ∧ ∃ (𝕜 : Type) (_ : Field 𝕜) (d r : ℕ)
      (X : ℕ → Matrix (Fin d) (Fin d) 𝕜),
      (∀ i j, (X i * X j - X j * X i).rank ≤ r) ∧ (∀ i, (X i * X i - X i).rank ≤ r) ∧
        2 ^ (k * Nat.clog 2 τ.size + k) *
            ((k * Nat.clog 2 τ.size + k + 1) * ((τ.size ^ k + k) * (τ.size ^ k + k))) * r <
          (1 - τ.arith X).rank) :
    ∀ F : FregeSystem inBasis, ¬ F.PolynomiallyBounded := by
  apply forall_not_polynomiallyBounded_of_not_clashSum
  intro k
  obtain ⟨τ, hτ, 𝕜, _, d, r, X, hcomm, hidem, hlt⟩ := h k
  refine ⟨τ, hτ, Matrix (Fin d) (Fin d) 𝕜, inferInstance, X, fun hcs => ?_⟩
  have hX : ∀ g, IsDefect X g → g.rank ≤ r := by
    intro g hg
    cases hg with
    | comm i j => exact hcomm i j
    | idem i => exact hidem i
  exact absurd (rank_le_of_defectSum hX (ClashSum.defectSum X hcs)) (not_le.2 hlt)

end TruthMines.FregeLowerBounds
