/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.DegreeTest
public import TruthMines.Results.TripleProductBasic.LeastNorm
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Separation of Schur coefficients at finite-order Satake data
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Separation on the torsion subgroup of the Satake torus

Repeated monomials are allowed. The relation isolates the sum of
all their coefficients.
-/

public lemma power_separation {m n : Rows} (h : m ≠ n) :
    ∃ D : Roots, IsOfFinOrder D ∧ powers D m ≠ powers D n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  let d := m i j + n i j + 1
  have hd : 0 < d := Nat.succ_pos _
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / d)
  have hp : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  let D : Roots := fun a b => if a = i then (if b = j then ζ else 1) else 1
  have he (r : Rows) : powers D r = ζ ^ r i j := by
    rw [powers,prod_eq_single i,prod_eq_single j]
    · simp [D]
    · intro b _ hb
      simp [D,hb]
    · simp
    · intro a _ ha
      simp [D,ha]
    · simp
  refine ⟨D,isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd,?_⟩,?_⟩
  · funext a b
    simp only [Pi.pow_apply,Pi.one_apply,D]
    split_ifs <;> simp [hp.pow_eq_one]
  rw [he,he]
  intro h'
  exact hj (hp.pow_inj (by unfold d; omega) (by unfold d; omega) h')

public lemma powers_product (D E : Roots) (m : Rows) :
    powers (D*E) m = powers D m * powers E m := by
  simp only [powers,Pi.mul_apply,mul_pow,prod_mul_distrib]

public lemma isolate {ι : Type} (s : Finset ι) (m : ι → Rows) (a : ι → ℂ) (r : Rows)
    (h : ∀ D, IsOfFinOrder D → (∑ i ∈ s, powers D (m i) * a i) = 0) :
    (∑ i ∈ s, if m i = r then a i else 0) = 0 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases he : ∀ i ∈ s, m i = r
    · rw [sum_congr rfl (fun i hi => ite_eq_left (he i hi))]
      simpa [powers] using h 1 IsOfFinOrder.one
    push Not at he
    obtain ⟨i,hi,hn⟩ := he
    obtain ⟨E,hE,hd⟩ := power_separation (Ne.symm hn)
    let b := fun j => (powers E (m j) - powers E (m i)) * a j
    have hb (D) (hD : IsOfFinOrder D) : (∑ j ∈ s.erase i, powers D (m j) * b j) = 0 := by
      have ht : (∑ j ∈ s, powers D (m j) * b j) = 0 := by
        have hp := hD.mul hE
        calc
          _ = (∑ j ∈ s, powers (D*E) (m j) * a j) -
              powers E (m i) * ∑ j ∈ s, powers D (m j) * a j := by
            rw [mul_sum,← sum_sub_distrib]
            apply sum_congr rfl
            intro j _
            rw [powers_product]
            unfold b
            ring
          _ = 0 := by rw [h _ hp,h _ hD,mul_zero,sub_zero]
      rw [← add_sum_erase _ _ hi] at ht
      simpa only [b,sub_self,zero_mul,mul_zero,zero_add] using ht
    have hk := ih _ (erase_ssubset hi) b hb
    rw [← add_sum_erase _ _ hi,ite_eq_right hn,zero_add]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    rw [mul_zero,mul_sum]
    refine Eq.trans ?_ hk
    apply sum_congr rfl
    intro j _
    by_cases hj : m j = r
    · simp [b,hj]
    · simp [hj]

/-!
## Recovering ordered rows by multiplying by the three alternants

Multiplication, with no division by an alternant, keeps the identity
valid at all repeated inputs.
-/

section

open Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)

@[expose] public def shifted (m : Rows) : Rows := fun i a => m i a + descentExponents a

public lemma multiply_alt (D : Roots) {m : Rows} (hm : ∀ i, Antitone (m i)) :
    vand D * schursAt D m = alt D (shifted m) := by
  rw [vand_eval,schursAt,dite_eq_left hm,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← map_mul,← schurPolynomial_bialternant,eval_polynomialAlternant_eq_det]
  rfl

public lemma shifted_strict {m : Rows} (hm : ∀ i, Antitone (m i)) (i : B) :
    StrictAnti (shifted m i) := by
  have hd : StrictAnti (descentExponents (n := 3)) := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro j
    fin_cases j <;> decide
  exact fun _ _ h => add_lt_add_of_le_of_lt (hm i h.le) (hd h)

public lemma shuffle_shifted {m r : Rows} (hm : ∀ i, Antitone (m i))
    (hr : ∀ i, Antitone (r i)) (τ : Weyl) :
    shuffle (shifted m) τ = shifted r ↔ τ = 1 ∧ m = r := by
  constructor
  · intro he
    have ht : τ = 1 := by
      funext i
      have hu : StrictMono (τ i) := by
        intro j k hjk
        by_contra! h
        have hh := (shifted_strict hm i).antitone h
        change shuffle (shifted m) τ i j ≤ shuffle (shifted m) τ i k at hh
        rw [he] at hh
        exact (shifted_strict hr i hjk).not_ge hh
      exact Equiv.ext fun j => le_antisymm (hu.le_id j) (hu.id_le j)
    subst τ
    refine ⟨rfl,?_⟩
    funext i j
    exact Nat.add_right_cancel (congrFun (congrFun he i) j)
  · rintro ⟨rfl,rfl⟩
    rfl

public lemma isolate_schur {ι : Type} (S : Finset ι) (m : ι → Rows) (a : ι → ℂ)
    (hm : ∀ j ∈ S, ∀ i, Antitone (m j i))
    (h : ∀ D, IsOfFinOrder D → (∑ j ∈ S, schursAt D (m j) * a j) = 0)
    {r : Rows} (hr : ∀ i, Antitone (r i)) :
    (∑ j ∈ S, if m j = r then a j else 0) = 0 := by
  let M (t : ι × Weyl) := shuffle (shifted (m t.1)) t.2
  let A (t : ι × Weyl) := parity t.2 * a t.1
  have ht (D : Roots) (hD : IsOfFinOrder D) :
      (∑ t ∈ S ×ˢ univ, powers D (M t) * A t) = 0 := by
    calc
      _ = vand D * ∑ j ∈ S, schursAt D (m j) * a j := by
        rw [sum_product,mul_sum]
        apply sum_congr rfl
        intro j hj
        rw [← mul_assoc,multiply_alt D (hm j hj),alt_sum,sum_mul]
        refine sum_congr rfl fun τ _ => ?_
        dsimp only [M,A]
        ring
      _ = _ := by rw [h D hD,mul_zero]
  refine Eq.trans ?_ (isolate _ M A (shifted r) ht)
  rw [sum_product]
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single (1 : Weyl)]
  · simp only [M,A,shuffle_shifted (hm j hj) hr,true_and]
    simp [parity]
  · intro τ _ hτ
    simp only [M,shuffle_shifted (hm j hj) hr,hτ,false_and,ite_false]
  · simp

end

/-!
## The periods determine the projection
-/

section

variable {v} {ξ : Scale v} {f g : Section v}

public theorem determine (hf : Admissible f) (hg : Admissible g) (he : matched ξ f g) :
    agreeAt (observation v ξ f) (observation v ξ g) := by
  intro s n hn
  by_cases h : (members s).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hs : ∀ i, Antitone (rows s n i) := by
      have h₀ := active_frequency hx hn
      have h₁ := rows_sorted h₀.1 h₀.2
      change ∀ i, Antitone (rows (tag (atFrequency n x)).1 (tag (atFrequency n x)).2 i) at h₁
      rwa [tagged,(mem_members.mp hx).2] at h₁
    have ha := isolate_schur (blockAt (charge s n)) (fun j => rows (tag j).1 (tag j).2)
      (gapAt ξ f g) (fun j hj =>
        rows_sorted (mem_block.mp hj).1 (mem_block.mp hj).2.1)
      (fun _ hD => block_schurs hf hg he hD _) hs
    rw [← sum_filter,packet_eq hn,sum_packet] at ha
    simp only [gapAt,atFrequency,tag,frequency,orderAt,sub_add_cancel,
      sum_sub_distrib] at ha
    exact sub_eq_zero.mp ha
  · simp [not_nonempty_iff_eq_empty.mp h]

public theorem determine_pieces (hf : Admissible f) (hg : Admissible g) (he : matched ξ f g) :
    agreeAt (piece v f) (piece v g) :=
  (observation_iff hf hg ξ).mp (determine hf hg he)

public theorem minimum_from_tests (C : StratumValues) (hf : Admissible f)
    (he : matched ξ f (assemble v C)) (hfin : (∑' x, term v (assemble v C) x) ≠ ⊤) :
    (∑' x, term v (assemble v C) x) ≤ (∑' x, term v f x) ∧
      ((∑' x, term v f x) = (∑' x, term v (assemble v C) x) → f = assemble v C) :=
  least_norm C hf (determine_pieces hf (admissible_assemble v C) he) hfin

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
