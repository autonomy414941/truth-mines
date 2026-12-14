module

public import TruthMines.GeometricFractions.Pade

/-!
# Selecting a single coordinate by elimination

Eliminate coordinates directly over K[T] to avoid introducing poles at
exceptional evaluation points. Only one fixed nonzero polynomial needs
to be cancelled in the last step for each coordinate.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

variable {K J : Type} [Field K] [Fintype J] {z : ℕ → K} {A : ℕ → J → K}

def Kills (z : ℕ → K) (A : ℕ → J → K) (R : J → K[X]) :=
  ∀ᶠ n in atTop, ∑ j, A n j * (R j).eval (z n) = 0

private theorem combine {R S : J → K[X]} (hr : Kills z A R) (hs : Kills z A S) (a b : K[X]) :
    Kills z A (fun j => a * R j - b * S j) := by
  filter_upwards [hr,hs] with n hn hm
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,mul_sub,sum_sub_distrib,
    mul_left_comm (A n _),← mul_sum,hn,hm,mul_zero,sub_zero]

private def basis (j i : J) : K[X] := if i = j then 1 else 0

private theorem focus (h : Separates (Kills z A)) (s : Finset J) (W : J → K[X]) (hw : W ≠ 0)
    (hs : ∀ j ∈ s, W j = 0) :
    ∃ R, Kills z A R ∧ (∀ j ∈ s, R j = 0) ∧ ∑ j, W j * R j ≠ 0 := by
  induction s using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨R,hr,he⟩ := h W hw
    exact ⟨R,hr,by simp,he⟩
  | @insert j s hj ih =>
    obtain ⟨R,hr,ht,he⟩ := ih (basis j) (fun he => by
      simpa [basis] using congrFun he j) (fun k hk => by
        simp [basis,show k ≠ j by rintro rfl; contradiction])
    have hn : R j ≠ 0 := by simpa [basis,ite_mul] using he
    let a := ∑ k, W k * R k
    let V k := R j * W k - a * basis (K := K) j k
    have hz : W j = 0 := hs j (mem_insert_self ..)
    have hv : V ≠ 0 := by
      intro he
      apply hw
      funext k
      by_cases h : k = j
      · exact h ▸ hz
      have hh := congrFun he k
      simpa [V,basis,h,hn] using hh
    obtain ⟨S,hu,hl,hv'⟩ := ih V hv (fun k hk => by
      simp [V,hs k (mem_insert_of_mem hk),basis,show k ≠ j by rintro rfl; contradiction])
    refine ⟨_,combine hu hr (R j) (S j),?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact sub_eq_zero.mpr (mul_comm ..)
      simp [ht k hk,hl k hk]
    have heq : ∑ k, V k * S k = ∑ k, W k * (R j * S k - S j * R k) := by
      simp only [V,sub_mul,sum_sub_distrib,mul_assoc,basis,ite_mul,one_mul,zero_mul,
        ← mul_sum,sum_ite_eq',mem_univ,ite_true,mul_sub,mul_left_comm (W _)]
      unfold a
      ring
    exact heq ▸ hv'

theorem Separates.zero (h : Separates (Kills z A))
    (hz : ∀ p : K[X], p ≠ 0 → ∀ᶠ n in atTop, p.eval (z n) ≠ 0) :
    ∀ᶠ n in atTop, A n = 0 := by
  have he (j : J) : ∀ᶠ n in atTop, A n j = 0 := by
    obtain ⟨R,hr,ht,hn⟩ := focus h (univ.erase j) (basis j)
      (fun he => by simpa [basis] using congrFun he j)
      (fun k hk => by simp [basis,(mem_erase.mp hk).1])
    have hne : R j ≠ 0 := by simpa [basis,ite_mul] using hn
    filter_upwards [hr,hz _ hne] with n ha hp
    rw [sum_eq_single j (by
      intro k hk hkj
      simp [ht k (mem_erase.mpr ⟨hkj,hk⟩)]) (by simp)] at ha
    exact (mul_eq_zero.mp ha).resolve_right hp
  filter_upwards [eventually_all.mpr he] with n hn
  exact funext hn

end TruthMines.GeometricFractions
