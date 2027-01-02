module

public import TruthMines.NumberTheory.HorizontalMinimumLocus.Statement
import TruthMines.NumberTheory.HorizontalMinimumLocus.Proof.Residues

/-!
# Construction of measures with prescribed leading residues
-/

@[expose] public section

noncomputable section

namespace TruthMines.NumberTheory.HorizontalMinimumLocus

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

variable {m : ℕ → ℕ}

theorem axis_order (χ : Character p m) (i : ℕ) :
    χ (axis p m i) ^ p ^ (m i + 1) = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  have he : p ^ (m i+1) • axis p m i = 0 := by
    funext j
    by_cases h : j = i
    · subst j
      simp [axis, nsmul_eq_mul]
    · simp [axis, Pi.single_eq_of_ne h]
  rw [he, AddChar.map_zero_eq_one]

theorem full_bool (χ : Character p m) (i : ℕ) : full χ i = 0 ∨ full χ i = 1 := by
  unfold full
  split <;> simp

theorem full_prod (χ : Character p m) (A : Finset ℕ) :
    (∏ i ∈ A, full χ i) = 0 ∨ (∏ i ∈ A, full χ i) = 1 := by
  by_cases h : ∃ i ∈ A, full χ i = 0
  · obtain ⟨i, hi, he⟩ := h
    exact Or.inl (prod_eq_zero hi he)
  · exact Or.inr (prod_eq_one (fun i hi ↦ (full_bool χ i).resolve_left
      (fun he ↦ h ⟨i, hi, he⟩)))

theorem evaluate_single (χ : Character p m) (x : Horizontal p m) (a : ℤ_[p]) :
    evaluate χ (AddMonoidAlgebra.single x a) = scalars p a * χ x :=
  AddMonoidAlgebra.liftNC_single (scalars p).toAddMonoidHom χ.toMonoidHom _ _

omit [Fact p.Prime] in
private theorem weights {A : Finset ℕ} {a : ℕ} (hA : A.Nonempty)
    (h : WithinWeight p m a A) :
    ∃ k : ℕ → ℕ, (∀ i ∈ A, k i ≠ 0) ∧
      ∑ i ∈ A, p ^ (A.sup m - m i) * k i = a * p ^ A.sup m := by
  obtain ⟨j, hj, hm⟩ := exists_mem_eq_sup A hA m
  let d := a * p ^ A.sup m - ∑ i ∈ A, p ^ (A.sup m - m i)
  refine ⟨fun i ↦ 1 + if i = j then d else 0, fun i _ ↦ Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _), ?_⟩
  simp only [mul_add, mul_one, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', hj, ↓reduceIte]
  rw [show A.sup m - m j = 0 by rw [hm]; exact Nat.sub_self _, pow_zero, one_mul]
  exact Nat.add_sub_of_le h

private theorem monomial_red (χ : Character p m) (A : Finset ℕ) (a : ℕ) (k : ℕ → ℕ)
    (hk : ∀ i ∈ A, k i ≠ 0)
    (hw : ∑ i ∈ A, p ^ (A.sup m - m i) * k i = a * p ^ A.sup m) :
    Red ((∏ i ∈ A, detector p (χ (axis p m i)) ^ k i) / (p : ℂ_[p]) ^ a)
      (∏ i ∈ A, full χ i) := by
  apply red_of_pow (A.sup m) (full_prod χ A)
  let N := A.sup m
  let w (i : ℕ) := p ^ (N - m i) * k i
  have hi (i : ℕ) (h : i ∈ A) :
      Red ((detector p (χ (axis p m i)) ^ (p ^ m i) / (p : ℂ_[p])) ^ w i) (full χ i) := by
    have hp := (detector_red (axis_order χ i)).pow (w i)
    change Red _ (full χ i ^ w i) at hp
    have hn : w i ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (hk i h)
    rcases full_bool χ i with e|e <;> rw [e] at hp ⊢ <;> simpa [hn] using hp
  have hp := Red.prod hi
  simp only [div_pow, prod_div_distrib, prod_pow_eq_pow_sum] at hp
  rw [show ∑ i ∈ A, w i = a * p ^ N from hw, pow_mul] at hp
  rw [div_pow, ← prod_pow]
  refine (Eq.mp (congrArg (fun z ↦ Red (z / ((p : ℂ_[p])^a)^(p^N)) (∏ i ∈ A, full χ i)) ?_) hp)
  apply prod_congr rfl
  intro i h
  rw [← pow_mul, ← pow_mul]
  congr 1
  dsimp [w, N]
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_sup h), mul_comm]

omit [Fact p.Prime] in
theorem project_axis (s : Finset ℕ) (i : ℕ) :
    project p m s (axis p m i) = if i ∈ s then axis p m i else 0 := by
  funext j
  by_cases h : j = i
  · subst j
    by_cases hi : i ∈ s <;> simp [project, axis, hi]
  · by_cases hi : i ∈ s <;> simp [project, axis, hi, Pi.single_eq_of_ne h]

private def delta (p : ℕ) [Fact p.Prime] (m : ℕ → ℕ) (i : ℕ) : GroupRing p m :=
  detector p (AddMonoidAlgebra.single (axis p m i) (1 : ℤ_[p]))

private theorem project_delta (i : ℕ) (s : Finset ℕ) :
    AddMonoidAlgebra.mapDomainRingHom ℤ_[p] (project p m s) (delta p m i) =
      if i ∈ s then delta p m i else 0 := by
  rw [delta, map_detector, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, project_axis]
  by_cases hi : i ∈ s
  · simp [hi]
  · simp [hi, ← AddMonoidAlgebra.one_def]

private theorem project_prod (s A : Finset ℕ) (k : ℕ → ℕ) (hk : ∀ i ∈ A, k i ≠ 0) :
    AddMonoidAlgebra.mapDomainRingHom ℤ_[p] (project p m s)
      (∏ i ∈ A, delta p m i ^ k i) =
    if A ⊆ s then ∏ i ∈ A, delta p m i ^ k i else 0 := by
  rw [map_prod]
  split
  next h =>
    exact prod_congr rfl (fun i hi ↦ by rw [map_pow, project_delta, ite_eq_left (h hi)])
  next h =>
    obtain ⟨i, hi, hs⟩ := not_subset.mp h
    apply prod_eq_zero hi
    rw [map_pow, project_delta]
    simp [hs, hk i hi]

private theorem piece {a : ℕ} {c : Finset ℕ → ℤ_[p]}
    (hc : ∀ A, ¬ WithinWeight p m a A → ‖c A‖ < 1) (A : Finset ℕ) :
    ∃ z : GroupRing p m,
      (∀ s, AddMonoidAlgebra.mapDomainRingHom ℤ_[p] (project p m s) z =
        if A ⊆ s then z else 0) ∧
      (∀ χ, Red (evaluate χ z / (p : ℂ_[p]) ^ a)
        (scalars p (c A) * ∏ i ∈ A, full χ i)) ∧
      (A = ∅ → evaluate 1 z = scalars p (c A) * (p : ℂ_[p]) ^ a) := by
  have hsc := Red.refl (show ‖scalars p (c A)‖ ≤ 1 by
    rw [scalar_norm]; exact PadicInt.norm_le_one _)
  rcases A.eq_empty_or_nonempty with rfl | hA
  · refine ⟨AddMonoidAlgebra.single 0 (c ∅) * (p : GroupRing p m) ^ a, ?_, ?_, ?_⟩
    · intro s
      rw [map_mul, map_pow, map_natCast, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, map_zero]
      simp
    · intro χ
      have hp := (Nat.cast_ne_zero (R := ℂ_[p])).mpr (Fact.out : p.Prime).ne_zero
      simpa [evaluate_single, hp] using hsc
    · intros
      simp [evaluate_single]
  have hn := hA.ne_empty
  by_cases h : WithinWeight p m a A
  · obtain ⟨k, hk, hw⟩ := weights hA h
    refine ⟨AddMonoidAlgebra.single 0 (c A) * ∏ i ∈ A, delta p m i ^ k i, ?_, ?_,
      fun h ↦ (hn h).elim⟩
    · intro s
      rw [map_mul, project_prod s A k hk, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, map_zero]
      simp [mul_ite]
    · intro χ
      rw [map_mul, evaluate_single, AddChar.map_zero_eq_one, mul_one, mul_div_assoc,
        map_prod]
      simp only [map_pow, delta, map_detector, evaluate_single, map_one, one_mul]
      exact hsc.mul (monomial_red χ A a k hk hw)
  · refine ⟨0, by simp, ?_, fun h ↦ (hn h).elim⟩
    intro χ
    have hz : Red (0 : ℂ_[p]) (scalars p (c A)) :=
      ⟨hsc.1, by simpa [scalar_norm] using hc A h⟩
    have hi : ‖∏ i ∈ A, full χ i‖ ≤ 1 := by
      rcases full_prod χ A with h|h <;> simp [h]
    simpa using hz.mul (Red.refl hi)

/-- Existence with exact normalization at the trivial character. -/
theorem construct {a : ℕ} {c : Finset ℕ → ℤ_[p]}
    (hc : ∀ A, ¬ WithinWeight p m a A → ‖c A‖ < 1) :
    ∃ μ : Measure p m, Realizes μ a c ∧
      evaluate 1 (μ.layer ∅) = scalars p (c ∅) * (p : ℂ_[p]) ^ a := by
  choose z hz using piece hc
  let u (s : Finset ℕ) := ∑ A ∈ s.powerset, z A
  have hcompat (s t : Finset ℕ) (h : s ⊆ t) :
      AddMonoidAlgebra.mapDomainRingHom ℤ_[p] (project p m s) (u t) = u s := by
    unfold u
    rw [map_sum]
    symm
    calc
      _ = ∑ A ∈ s.powerset, AddMonoidAlgebra.mapDomainRingHom ℤ_[p] (project p m s) (z A) := by
        apply sum_congr rfl
        intro A hA
        rw [(hz A).1, ite_eq_left (mem_powerset.mp hA)]
      _ = _ := by
        exact sum_subset (powerset_mono.mpr h) (fun A _ ht ↦ by
          rw [(hz A).1, ite_eq_right (mt mem_powerset.mpr ht)])
  refine ⟨⟨u, hcompat⟩, ?_, ?_⟩
  · intro s χ _
    change ‖evaluate χ (u s) / _ - _‖ < 1
    unfold u pattern
    rw [map_sum, div_eq_mul_inv, sum_mul]
    simp_rw [← div_eq_mul_inv]
    exact (Red.sum (s := s.powerset) (fun A _ ↦ (hz A).2.1 χ)).2
  · change evaluate 1 (u ∅) = _
    simpa [u] using (hz ∅).2.2 rfl

end TruthMines.NumberTheory.HorizontalMinimumLocus
