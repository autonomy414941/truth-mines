module

public import TruthMines.FregeLowerBounds.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Frege systems over the same basis simulate each other

Cook–Reckhow: any two Frege systems `F`, `F'` over the same connectives polynomially simulate each
other. Every rule of `F` is sound, hence derivable in `F'` by a fixed derivation, and an `F`-proof
is translated inference by inference by substitution instances of these fixed derivations.

* `FregeSystem.simulation`: there is a constant `K` such that every `F`-proof `π` is contained in
  an `F'`-proof `π'` with `π'.length ≤ K * π.length` and
  `proofSize π' ≤ K * π.length * proofSize π`;
* `FregeSystem.polynomiallyBounded_iff`: polynomial boundedness does not depend on the Frege
  system over a fixed basis.

Hence, over a fixed basis, the open problem `¬ F.PolynomiallyBounded` is one statement, not a
family of statements. (Independence of the basis is Reckhow's theorem, which is not formalized
here.)
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

/-! ## Variables and sizes of substitution instances -/

/-- The variable `v` occurs in the formula. -/
def Formula.HasVar (v : ℕ) : Formula B → Prop
  | .var n => n = v
  | .app _ args => ∃ i, (args i).HasVar v

theorem Formula.subst_congr {θ θ' : ℕ → Formula B} {A : Formula B}
    (h : ∀ v, A.HasVar v → θ v = θ' v) : A.subst θ = A.subst θ' := by
  induction A with
  | var n => exact h n rfl
  | app o args ih =>
    simp only [Formula.subst]
    congr 1
    funext i
    exact ih i fun v hv => h v ⟨i, hv⟩

theorem Formula.size_le_size_subst {θ : ℕ → Formula B} {A : Formula B} {v : ℕ}
    (h : A.HasVar v) : (θ v).size ≤ (A.subst θ).size := by
  induction A with
  | var n =>
    cases h
    exact le_rfl
  | app o args ih =>
    obtain ⟨i, hi⟩ := h
    calc (θ v).size ≤ ((args i).subst θ).size := ih i hi
      _ ≤ ∑ j, ((args j).subst θ).size :=
        Finset.single_le_sum (f := fun j => ((args j).subst θ).size)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ((Formula.app o args).subst θ).size := by simp [Formula.subst, Formula.size]

theorem Formula.size_subst_le {θ : ℕ → Formula B} {M : ℕ} (hM : 1 ≤ M)
    (h : ∀ v, (θ v).size ≤ M) (A : Formula B) : (A.subst θ).size ≤ A.size * M := by
  induction A with
  | var n => simpa [Formula.subst, Formula.size] using h n
  | app o args ih =>
    simp only [Formula.subst, Formula.size]
    calc 1 + ∑ i, ((args i).subst θ).size ≤ M + ∑ i, (args i).size * M :=
          Nat.add_le_add hM (Finset.sum_le_sum fun i _ => ih i)
      _ = (1 + ∑ i, (args i).size) * M := by rw [Nat.add_mul, Finset.sum_mul, one_mul]

theorem proofSize_cons (A : Formula B) (π : List (Formula B)) :
    proofSize (A :: π) = A.size + proofSize π := by
  simp [proofSize]

theorem proofSize_append (π ρ : List (Formula B)) :
    proofSize (π ++ ρ) = proofSize π + proofSize ρ := by
  simp [proofSize]

theorem size_le_proofSize {π : List (Formula B)} {A : Formula B} (h : A ∈ π) :
    A.size ≤ proofSize π := by
  induction π with
  | nil => simp at h
  | cons C π ih =>
    rw [proofSize_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact le_trans (ih h) (Nat.le_add_left _ _)

theorem length_le_proofSize (π : List (Formula B)) : π.length ≤ proofSize π := by
  induction π with
  | nil => simp [proofSize]
  | cons C π ih =>
    rw [proofSize_cons, List.length_cons]
    have := C.size_pos
    omega

theorem proofSize_map_subst_le {θ : ℕ → Formula B} {M : ℕ} (hM : 1 ≤ M)
    (h : ∀ v, (θ v).size ≤ M) (π : List (Formula B)) :
    proofSize (π.map fun A => A.subst θ) ≤ proofSize π * M := by
  induction π with
  | nil => simp [proofSize]
  | cons C π ih =>
    rw [List.map_cons, proofSize_cons, proofSize_cons, Nat.add_mul]
    exact Nat.add_le_add (Formula.size_subst_le hM h C) ih

/-! ## Operations on derivations -/

/-- Every line of a derivation is a hypothesis or the conclusion of an inference from lines of
the derivation. -/
theorem Derivation.justified {R : List (Rule B)} {Γ : Set (Formula B)} {π : List (Formula B)}
    (h : Derivation R Γ π) : ∀ A ∈ π, A ∈ Γ ∨ ∃ r ∈ R, ∃ θ : ℕ → Formula B,
      r.concl.subst θ = A ∧ ∀ P ∈ r.prems, P.subst θ ∈ π := by
  induction h with
  | nil => simp
  | @hyp π C _ hC ih =>
    intro A hA
    rcases List.mem_cons.1 hA with rfl | hA
    · exact Or.inl hC
    · rcases ih A hA with h | ⟨r, hr, θ, hθ, hp⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, θ, hθ, fun P hP => List.mem_cons_of_mem _ (hp P hP)⟩
  | @rule π r θ _ hr hp ih =>
    intro A hA
    rcases List.mem_cons.1 hA with rfl | hA
    · exact Or.inr ⟨r, hr, θ, rfl, fun P hP => List.mem_cons_of_mem _ (hp P hP)⟩
    · rcases ih A hA with h | ⟨r', hr', θ', hθ', hp'⟩
      · exact Or.inl h
      · exact Or.inr ⟨r', hr', θ', hθ', fun P hP => List.mem_cons_of_mem _ (hp' P hP)⟩

/-- A line already present in a derivation may be repeated. -/
theorem Derivation.cons_of_mem {R : List (Rule B)} {Γ : Set (Formula B)} {π : List (Formula B)}
    (h : Derivation R Γ π) {A : Formula B} (hA : A ∈ π) : Derivation R Γ (A :: π) := by
  rcases h.justified A hA with hΓ | ⟨r, hr, θ, rfl, hp⟩
  · exact .hyp h hΓ
  · exact .rule r θ h hr hp

/-- Substituting into a derivation from `Γ` and discharging the instances of its hypotheses by a
derivation `ρ` that already contains them. -/
theorem Derivation.splice {R : List (Rule B)} {Γ Δ : Set (Formula B)} {π ρ : List (Formula B)}
    (θ : ℕ → Formula B) (h : Derivation R Γ π) (hρ : Derivation R Δ ρ)
    (hΓ : ∀ P ∈ Γ, P.subst θ ∈ ρ) :
    Derivation R Δ ((π.map fun A => A.subst θ) ++ ρ) := by
  induction h with
  | nil => simpa using hρ
  | hyp _ hA ih => exact ih.cons_of_mem (List.mem_append_right _ (hΓ _ hA))
  | rule r θ₀ _ hr hp ih =>
    rw [List.map_cons, List.cons_append, Formula.subst_subst]
    refine .rule r _ ih hr fun P hP => ?_
    rw [← Formula.subst_subst]
    exact List.mem_append_left _ (List.mem_map_of_mem (f := fun A => A.subst θ) (hp P hP))

/-! ## The simulation -/

private theorem le_sum_map_of_mem {α : Type} (f : α → ℕ) {l : List α} {a : α} (h : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact le_trans (ih h) (Nat.le_add_left _ _)

open Classical in
/-- **Cook–Reckhow simulation over a fixed basis.** For Frege systems `F`, `F'` over the same
basis there is a constant `K` such that every `F`-proof `π` is contained in an `F'`-proof `π'`
with at most `K * π.length` lines and at most `K * π.length * proofSize π` symbols. -/
theorem FregeSystem.simulation (F F' : FregeSystem B) :
    ∃ K : ℕ, ∀ π : List (Formula B), Derivation F.rules ∅ π →
      ∃ π', Derivation F'.rules ∅ π' ∧ (∀ A ∈ π, A ∈ π') ∧
        π'.length ≤ K * π.length ∧ proofSize π' ≤ K * π.length * proofSize π := by
  have hsim : ∀ r ∈ F.rules, ∃ ρ, Derivation F'.rules {P | P ∈ r.prems} ρ ∧ r.concl ∈ ρ :=
    fun r hr => F'.complete r.prems r.concl (F.sound r hr)
  choose! sim hsim using hsim
  refine ⟨(F.rules.map fun r => proofSize (sim r)).sum, fun π hπ => ?_⟩
  set K := (F.rules.map fun r => proofSize (sim r)).sum with hK
  induction hπ with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp [proofSize]⟩
  | hyp _ hA => exact absurd hA (Set.notMem_empty _)
  | @rule π r θ _ hr hp ih =>
    obtain ⟨π', hπ', hsub, hlen, hsize⟩ := ih
    have hKr : proofSize (sim r) ≤ K := le_sum_map_of_mem (fun r => proofSize (sim r)) hr
    set S := proofSize (r.concl.subst θ :: π) with hS
    have hS1 : 1 ≤ S := by
      rw [hS, proofSize_cons]
      exact le_trans (Formula.size_pos _) (Nat.le_add_right _ _)
    have hSπ : proofSize π ≤ S := by
      rw [hS, proofSize_cons]
      exact Nat.le_add_left _ _
    let θ' : ℕ → Formula B := fun v =>
      if ∃ X ∈ r.concl :: r.prems, X.HasVar v then θ v else .var 0
    have hagree : ∀ X ∈ r.concl :: r.prems, X.subst θ' = X.subst θ := by
      intro X hX
      refine Formula.subst_congr fun v hv => ?_
      have : ∃ X ∈ r.concl :: r.prems, X.HasVar v := ⟨X, hX, hv⟩
      simp only [θ', this, ↓reduceIte]
    have hθ' : ∀ v, (θ' v).size ≤ S := by
      intro v
      by_cases hv : ∃ X ∈ r.concl :: r.prems, X.HasVar v
      · obtain ⟨X, hX, hXv⟩ := hv
        have h1 : (θ' v).size = (θ v).size := by
          have : ∃ X ∈ r.concl :: r.prems, X.HasVar v := ⟨X, hX, hXv⟩
          simp only [θ', this, ↓reduceIte]
        have hmem : X.subst θ ∈ r.concl.subst θ :: π := by
          rcases List.mem_cons.1 hX with rfl | hX
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hp X hX)
        rw [h1]
        exact le_trans (Formula.size_le_size_subst hXv) (size_le_proofSize hmem)
      · have h1 : θ' v = .var 0 := by simp only [θ', hv, ↓reduceIte]
        rw [h1]
        exact hS1
    refine ⟨((sim r).map fun A => A.subst θ') ++ π', ?_, ?_, ?_, ?_⟩
    · refine Derivation.splice θ' (hsim r hr).1 hπ' fun P hP => ?_
      rw [hagree P (List.mem_cons_of_mem _ hP)]
      exact hsub _ (hp P hP)
    · intro A hA
      rcases List.mem_cons.1 hA with rfl | hA
      · rw [← hagree r.concl List.mem_cons_self]
        exact List.mem_append_left _
          (List.mem_map_of_mem (f := fun A => A.subst θ') (hsim r hr).2)
      · exact List.mem_append_right _ (hsub A hA)
    · rw [List.length_append, List.length_map, List.length_cons, Nat.mul_succ]
      have := length_le_proofSize (sim r)
      omega
    · rw [proofSize_append, List.length_cons]
      have h1 : proofSize ((sim r).map fun A => A.subst θ') ≤ K * S :=
        le_trans (proofSize_map_subst_le hS1 hθ' (sim r)) (Nat.mul_le_mul_right _ hKr)
      have h2 : K * π.length * proofSize π ≤ K * π.length * S := Nat.mul_le_mul_left _ hSπ
      calc proofSize ((sim r).map fun A => A.subst θ') + proofSize π'
          ≤ K * S + K * π.length * S := Nat.add_le_add h1 (le_trans hsize h2)
        _ = K * (π.length + 1) * S := by ring

private theorem poly_absorb (C m n : ℕ) (hn : 1 ≤ n) : C * n ^ m ≤ n ^ (m + C) + (m + C) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : n = 1 := by omega
    subst h1
    simp only [one_pow, mul_one]
    omega
  · have hC : C ≤ n ^ C :=
      le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := C))) (Nat.pow_le_pow_left h C)
    calc C * n ^ m ≤ n ^ C * n ^ m := Nat.mul_le_mul_right _ hC
      _ = n ^ (m + C) := by rw [← pow_add, add_comm]
      _ ≤ n ^ (m + C) + (m + C) := Nat.le_add_right _ _

/-- Polynomial boundedness transfers between Frege systems over the same basis. -/
theorem FregeSystem.PolynomiallyBounded.transfer {F : FregeSystem B} (h : F.PolynomiallyBounded)
    (F' : FregeSystem B) : F'.PolynomiallyBounded := by
  obtain ⟨K, hK⟩ := F.simulation F'
  obtain ⟨k, hk⟩ := h
  refine ⟨2 * k + K * (k + 1) ^ 2, fun τ hτ => ?_⟩
  obtain ⟨π, ⟨hπ, hmem⟩, hsize⟩ := hk τ hτ
  obtain ⟨π', hπ', hsub, -, hsize'⟩ := hK π hπ
  refine ⟨π', ⟨hπ', hsub τ hmem⟩, ?_⟩
  have hn : 1 ≤ τ.size := τ.size_pos
  have hpow : 1 ≤ τ.size ^ k := Nat.one_le_pow _ _ hn
  have hb : proofSize π ≤ (k + 1) * τ.size ^ k := by nlinarith
  have hlen : π.length ≤ (k + 1) * τ.size ^ k := le_trans (length_le_proofSize π) hb
  calc proofSize π' ≤ K * π.length * proofSize π := hsize'
    _ ≤ K * ((k + 1) * τ.size ^ k) * ((k + 1) * τ.size ^ k) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hlen) hb
    _ = K * (k + 1) ^ 2 * τ.size ^ (2 * k) := by ring
    _ ≤ τ.size ^ (2 * k + K * (k + 1) ^ 2) + (2 * k + K * (k + 1) ^ 2) :=
      poly_absorb _ _ _ hn

/-- Over a fixed basis, polynomial boundedness does not depend on the Frege system. -/
theorem FregeSystem.polynomiallyBounded_iff (F F' : FregeSystem B) :
    F.PolynomiallyBounded ↔ F'.PolynomiallyBounded :=
  ⟨fun h => h.transfer F', fun h => h.transfer F⟩

end TruthMines.FregeLowerBounds
