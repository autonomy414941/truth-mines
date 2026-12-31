module

public import TruthMines.Results.SparseSeries.Statement
public import TruthMines.Results.SparseSeries.Conjugates

/-!
# Adding one monomial to a product of residues

Use an independent list of multiplicities for each automorphism.
To multiply the component indexed by τ, increment the list indexed
by its inverse. All other factors are unchanged. Division of the
exponents in that list produces powers of the original bases.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (Powers)
open scoped Classical Topology

variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]

def inc {J : Type} (a : J → ℕ) (j k : J) : ℕ := a k + if k = j then 1 else 0

theorem inc_box {J : Type} {m : ℕ} (a : Powers J m) (j : J) :
    ∃ b : Powers J (m+1), counts b = inc (counts a) j := by
  refine ⟨fun k => ⟨inc (counts a) j k, ?_⟩, rfl⟩
  have := (a k).isLt
  unfold inc counts
  split <;> omega

variable (α : I → K) (c : J → K) (u : J → I → ℕ) (D : ℕ)

def remainder (a : J → ℕ) (i : I) := (∑ j, a j * u j i) % D

def carry (a : J → ℕ) (j : J) (i : I) := (remainder u D a i + u j i) / D

def part (a : J → ℕ) : K := (∏ j, c j ^ a j) * mon α (remainder u D a)

def removed (q : I → ℕ) : K := ∏ i, (α i ^ D) ^ q i

omit [Fintype I] in
private theorem inc_eq (a : J → ℕ) (j : J) (i : I) :
    remainder u D (inc a j) i + D * carry u D a j i = remainder u D a i + u j i := by
  have h : ∑ k, inc a j k * u k i = (∑ k, a k * u k i) + u j i := by
    simp [inc, add_mul, sum_add_distrib, ite_mul]
  unfold carry remainder
  rw [h, ← Nat.mod_add_mod, Nat.mod_add_div]

omit [NumberField K] in
theorem part_mul (a : J → ℕ) (j : J) :
    part α c u D a * (c j * mon α (u j)) =
      part α c u D (inc a j) * removed α D (carry u D a j) := by
  have hc : ∏ k, c k ^ inc a j k = (∏ k, c k ^ a k) * c j := by
    simp only [inc, pow_add, prod_mul_distrib]
    simp
  unfold part
  rw [mul_mul_mul_comm, hc, mul_assoc (_ * c j)]
  congr 1
  unfold mon removed
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_add, ← pow_add, inc_eq]

def bundle (a : Sym K × J → ℕ) : K :=
  ∏ τ : Sym K, τ (part α c u D (fun j => a (τ,j)))

@[simp] theorem bundle_zero : bundle α c u D 0 = 1 := by
  simp [bundle,part,mon,remainder]

theorem bundle_mul (a : Sym K × J → ℕ) (j : J) (τ : Sym K) :
    τ (bundle α c u D a) * (c j * mon α (u j)) =
      τ (bundle α c u D (inc a (τ⁻¹,j))) *
        removed α D (carry u D (fun k => a (τ⁻¹,k)) j) := by
  let v (b : Sym K × J → ℕ) (φ : Sym K) := φ (part α c u D fun k => b (φ,k))
  let a' := inc a (τ⁻¹,j)
  have he : ∏ φ ∈ univ.erase τ⁻¹, v a' φ = ∏ φ ∈ univ.erase τ⁻¹, v a φ := by
    apply prod_congr rfl
    intro φ hφ
    have hne := (mem_erase.mp hφ).1
    simp [v, a', inc, hne]
  have hv : ∀ b, τ (bundle α c u D b) =
      part α c u D (fun k => b (τ⁻¹,k)) * τ (∏ φ ∈ univ.erase τ⁻¹, v b φ) := by
    intro b
    change τ (∏ φ, v b φ) = _
    rw [← mul_prod_erase _ _ (mem_univ τ⁻¹), map_mul]
    change τ (τ⁻¹ _) * _ = _
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl
  change _ = τ (bundle α c u D a') * _
  rw [hv, hv, he, mul_right_comm, part_mul, mul_right_comm]
  have ha : (fun k => a' (τ⁻¹,k)) = inc (fun k => a (τ⁻¹,k)) j := by
    funext k
    simp [a',inc]
  rw [ha]

end TruthMines.SparseSeries
