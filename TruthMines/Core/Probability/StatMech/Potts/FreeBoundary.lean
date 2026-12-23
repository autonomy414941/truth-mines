module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TruthMines.Core.Probability.StatMech.Potts.Decomposition
public import TruthMines.Core.Probability.StatMech.Potts.Specification

/-!
# Means of characters for the free boundary condition

Let the spins form a finite abelian group, and let `ψ` be a character of the group of configurations
on a finite set `Δ` of sites. For the Potts model with the free boundary condition, the mean of `ψ`
is the probability that `ψ` is trivial on the configurations which are constant on the open edges
(`openSum_spinCharacter`). This is an increasing event. So the mean increases with the volume, for
volumes which contain `Δ` (`freeMean_mono`, `freeMean_eq_of_subset`), and it converges
(`exists_freeMean_limit`).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Filter Topology

variable {V S : Type*} {G : SimpleGraph V} [G.LocallyFinite] [AddCommGroup S] [Fintype S]
  {Δ Λ Λ' W W' : Finset V} {t : ℝ}

/-! ## Characters -/

omit [Fintype S] in
/-- The function of the spins in `Δ` which is given by a character `ψ` of the group `Δ → S`. -/
def spinCharacter (Δ : Finset V) (ψ : AddChar (Δ → S) ℂ) (σ : V → S) : ℂ := ψ (Δ.restrict σ)

theorem norm_spinCharacter (ψ : AddChar (Δ → S) ℂ) (σ : V → S) : ‖spinCharacter Δ ψ σ‖ = 1 :=
  AddChar.norm_apply _ _

omit [Fintype S] in
theorem dependsOn_spinCharacter (ψ : AddChar (Δ → S) ℂ) :
    DependsOn (spinCharacter Δ ψ) (Δ : Set V) := fun σ σ' h ↦ by
  have : Δ.restrict σ = Δ.restrict σ' := funext fun x ↦ h x x.2
  rw [spinCharacter, spinCharacter, this]

/-- The character `ψ` is trivial on the configurations in `K`, extended by `0`. -/
def IsTrivialOn (ψ : AddChar (Δ → S) ℂ) (K : AddSubgroup (Λ → S)) : Prop :=
  ∀ τ ∈ K, spinCharacter Δ ψ (extendSpin Λ 0 τ) = 1

open Classical in
/-- The sum of a character over a subgroup of configurations. -/
theorem sum_spinCharacter (ψ : AddChar (Δ → S) ℂ) (K : AddSubgroup (Λ → S)) :
    ∑ τ : Λ → S, (if τ ∈ K then spinCharacter Δ ψ (extendSpin Λ 0 τ) else 0) =
      if IsTrivialOn ψ K then (Nat.card K : ℂ) else 0 := by
  let r : (Λ → S) →+ (Δ → S) :=
    { toFun τ := Δ.restrict (extendSpin Λ 0 τ)
      map_zero' := by
        funext x
        by_cases hx : (x : V) ∈ Λ
        · exact extendSpin_of_mem hx
        · exact extendSpin_of_notMem hx
      map_add' τ τ' := by
        rw [← add_zero (0 : V → S), extendSpin_add, add_zero]
        rfl }
  refine (sum_addChar_subgroup (ψ.compAddMonoidHom r) K).trans ?_
  congr

open Classical in
/-- The sum of a character over the sets of open edges in `P` is a sum over those sets for which the
character is trivial on the configurations which are constant on the open edges. -/
theorem openSum_spinCharacter (ψ : AddChar (Δ → S) ℂ) (P : Finset (Finset (Sym2 V))) :
    openSum Λ t (0 : V → S) P (spinCharacter Δ ψ) =
      ((∑ s ∈ P, if IsTrivialOn ψ (constantSpins (S := S) Λ s) then
        subgroupWeight t (constantSpins (S := S) Λ) s else 0 : ℝ) : ℂ) := by
  rw [openSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h : ∑ τ : Λ → S, (if IsConstantOn (extendSpin Λ (0 : V → S) τ) s then
      (t : ℂ) ^ s.card * spinCharacter Δ ψ (extendSpin Λ 0 τ) else 0) =
      (t : ℂ) ^ s.card * ∑ τ : Λ → S,
        if τ ∈ constantSpins (S := S) Λ s then spinCharacter Δ ψ (extendSpin Λ 0 τ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [mul_ite, mul_zero]
    exact if_congr mem_constantSpins.symm rfl rfl
  rw [h, sum_spinCharacter]
  split_ifs <;> simp [subgroupWeight]

omit [Fintype S] in
theorem spinCharacter_one :
    spinCharacter (S := S) (∅ : Finset V) (1 : AddChar ((∅ : Finset V) → S) ℂ) = fun _ ↦ 1 := by
  funext σ
  simp [spinCharacter]

omit [Fintype S] in
theorem isTrivialOn_one (K : AddSubgroup (Λ → S)) :
    IsTrivialOn (1 : AddChar ((∅ : Finset V) → S) ℂ) K := fun τ _ ↦ by rw [spinCharacter_one]

theorem openSum_one (P : Finset (Finset (Sym2 V))) :
    openSum Λ t (0 : V → S) P (fun _ ↦ 1) =
      ((∑ s ∈ P, subgroupWeight t (constantSpins (S := S) Λ) s : ℝ) : ℂ) := by
  classical
  have h := openSum_spinCharacter (S := S) (Λ := Λ) (t := t) (1 : AddChar ((∅ : Finset V) → S) ℂ) P
  simpa only [spinCharacter_one, isTrivialOn_one, ite_true] using h

/-! ## The free mean -/

open Classical in
variable (G) in
/-- The mean of the character `ψ` for the Potts model on `W` with the free boundary condition, where
`t = exp β - 1`. It is computed in a volume `Λ`. If `Δ ⊆ Λ` and `W ⊆ Λ`, it does not change if `Λ`
is enlarged (`freeMean_eq_of_subset`). Sites of `Δ` which are not in `Λ` have the spin `0`. -/
noncomputable def freeMean (Λ W : Finset V) (t : ℝ) (ψ : AddChar (Δ → S) ℂ) : ℝ :=
  (∑ s ∈ (edgesWithin G W).powerset, if IsTrivialOn ψ (constantSpins (S := S) Λ s) then
    subgroupWeight t (constantSpins (S := S) Λ) s else 0) /
      ∑ s ∈ (edgesWithin G W).powerset, subgroupWeight t (constantSpins (S := S) Λ) s

theorem freeMean_mem_Icc (ht : 0 ≤ t) (ψ : AddChar (Δ → S) ℂ) :
    freeMean G Λ W t ψ ∈ Set.Icc 0 1 := by
  classical
  have h₀ := sum_subgroupWeight_pos (H := constantSpins (S := S) Λ) ht (edgesWithin G W)
  have h₁ (s : Finset (Sym2 V)) := subgroupWeight_nonneg (H := constantSpins (S := S) Λ) ht s
  refine ⟨div_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) h₀.le, (div_le_one h₀).2
    (Finset.sum_le_sum fun s _ ↦ ?_)⟩ <;> split_ifs
  exacts [h₁ s, le_rfl, le_rfl, h₁ s]

theorem freeMean_mono (ht : 0 ≤ t) (h : W ⊆ W') (ψ : AddChar (Δ → S) ℂ) :
    freeMean G Λ W t ψ ≤ freeMean G Λ W' t ψ := by
  classical
  have key := sum_subgroupWeight_mul_le (H := constantSpins (S := S) Λ) ht constantSpins_union ⊤
    (edgesWithin_mono (G := G) h) (P := IsTrivialOn ψ) fun K K' hK hP τ hτ ↦ hP τ (hK hτ)
  simp only [inf_top_eq] at key
  rw [freeMean, freeMean, div_le_div_iff₀ (sum_subgroupWeight_pos ht _)
    (sum_subgroupWeight_pos ht _)]
  linarith

open Classical in
/-- In a larger volume, the additional free spins only give a factor. -/
theorem card_mul_openSum (h : Λ ⊆ Λ') (hW : W ⊆ Λ) {f : (V → S) → ℂ}
    (hf : DependsOn f (Λ : Set V)) :
    (Fintype.card (Λ → S) : ℂ) * openSum Λ' t 0 (edgesWithin G W).powerset f =
      Fintype.card (Λ' → S) * openSum Λ t 0 (edgesWithin G W).powerset f := by
  rw [openSum, openSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  let g (σ : V → S) : ℂ := if IsConstantOn σ s then (t : ℂ) ^ s.card * f σ else 0
  have hg : DependsOn g (Λ : Set V) := fun σ σ' hσ ↦ by
    have h₁ : IsConstantOn σ s ↔ IsConstantOn σ' s := forall₂_congr fun e he ↦
      isDiag_map_congr fun x hx ↦
        hσ x (hW ((mem_edgesWithin.1 (Finset.mem_powerset.1 hs he)).2 x hx))
    simp only [g, h₁, hf hσ]
  have key := sum_extendSpin_swap h (0 : V → S) fun σ _ ↦ g σ
  have h₂ (σ : V → S) (ρ : Λ → S) : g (extendSpin Λ σ ρ) = g (extendSpin Λ 0 ρ) :=
    hg fun x hx ↦ by rw [extendSpin_of_mem hx, extendSpin_of_mem hx]
  simp only [h₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at key
  exact key

/-- The free mean does not depend on the volume `Λ` in which it is computed, provided that `Λ`
contains `W` and the set `Δ` of the character. -/
theorem freeMean_eq_of_subset (hΔ : Δ ⊆ Λ) (h : Λ ⊆ Λ') (hW : W ⊆ Λ)
    (ht : 0 ≤ t) (ψ : AddChar (Δ → S) ℂ) : freeMean G Λ' W t ψ = freeMean G Λ W t ψ := by
  classical
  have h₁ := card_mul_openSum (G := G) (t := t) h hW
    ((dependsOn_spinCharacter ψ).mono (Finset.coe_subset.2 hΔ))
  have h₂ := card_mul_openSum (G := G) (S := S) (t := t) h hW (f := fun _ ↦ 1) fun _ _ _ ↦ rfl
  rw [openSum_spinCharacter, openSum_spinCharacter] at h₁
  rw [openSum_one, openSum_one] at h₂
  norm_cast at h₁ h₂
  have hc (Λ : Finset V) : (0 : ℝ) < Fintype.card (Λ → S) := by exact_mod_cast Fintype.card_pos
  rw [freeMean, freeMean, div_eq_div_iff (sum_subgroupWeight_pos ht _).ne'
    (sum_subgroupWeight_pos ht _).ne']
  refine mul_left_cancel₀ (mul_pos (hc Λ) (hc Λ')).ne' ?_
  linear_combination (Fintype.card (Λ' → S) *
    ∑ s ∈ (edgesWithin G W).powerset, subgroupWeight t (constantSpins (S := S) Λ) s) * h₁ -
    (Fintype.card (Λ' → S) * ∑ s ∈ (edgesWithin G W).powerset,
      if IsTrivialOn ψ (constantSpins (S := S) Λ s) then
        subgroupWeight t (constantSpins (S := S) Λ) s else 0) * h₂

variable (G) in
/-- **The free means of characters converge** as the volume increases. -/
theorem exists_freeMean_limit (ht : 0 ≤ t) (ψ : AddChar (Δ → S) ℂ) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0, ∃ Λ₀, Δ ⊆ Λ₀ ∧ ∀ W Λ, Λ₀ ⊆ W → W ⊆ Λ →
      |freeMean G Λ W t ψ - a| ≤ ε := by
  let L (Λ : {Λ : Finset V // Δ ⊆ Λ}) : ℝ := freeMean G Λ.1 Λ.1 t ψ
  have hL : Monotone L := fun Λ Λ' h ↦ by
    have h : Λ.1 ⊆ Λ'.1 := h
    exact (freeMean_eq_of_subset Λ.2 h subset_rfl ht ψ).symm.trans_le (freeMean_mono ht h ψ)
  have hb : BddAbove (Set.range L) := ⟨1, by rintro _ ⟨Λ, rfl⟩; exact (freeMean_mem_Icc ht ψ).2⟩
  have : Nonempty {Λ : Finset V // Δ ⊆ Λ} := ⟨⟨Δ, subset_rfl⟩⟩
  refine ⟨⨆ Λ, L Λ, ⟨(freeMean_mem_Icc ht ψ).1.trans (le_ciSup hb ⟨Δ, subset_rfl⟩),
    ciSup_le fun Λ ↦ (freeMean_mem_Icc ht ψ).2⟩, fun ε hε ↦ ?_⟩
  obtain ⟨Λ₀, h₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ Λ, L Λ) hε)
  refine ⟨Λ₀.1, Λ₀.2, fun W Λ h₁ h₂ ↦ ?_⟩
  have h₃ : freeMean G Λ W t ψ = L ⟨W, Λ₀.2.trans h₁⟩ :=
    freeMean_eq_of_subset (Λ₀.2.trans h₁) h₂ subset_rfl ht ψ
  have h₄ : L Λ₀ ≤ L ⟨W, Λ₀.2.trans h₁⟩ := hL h₁
  have h₅ := le_ciSup hb ⟨W, Λ₀.2.trans h₁⟩
  rw [h₃, abs_le]
  constructor <;> linarith

end TruthMines.Core.Probability.StatMech
