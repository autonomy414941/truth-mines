module

public import TruthMines.Results.GeometricFractions.Elimination

/-!
# Choosing one box for an entire sequence of tuples

First minimize the degree in one variable that occurs in every
relation. Next minimize the sum of degrees. Inside the resulting box,
all relations at a fixed time are polynomial multiples of a single one.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {K I : Type} [Field K] {y : ℕ → I → K⟦X⟧} {d : I → ℕ}

def Holds (y : I → K⟦X⟧) (d : I → ℕ) (P : Form I K) : Prop :=
  P ≠ 0 ∧ read y P = 0 ∧ InBox d P

structure Tight (y : ℕ → I → K⟦X⟧) (d : I → ℕ) : Prop where
  full : ∀ n P, Holds (y n) d P → ∀ i, P.degreeOf i = d i
  factor : ∀ n P, Holds (y n) d P → Prime P →
    ∀ Q, InBox d Q → read (y n) Q = 0 → ∃ c : K[X], Q = C c * P

theorem exists_prime {z : I → K⟦X⟧} {P : Form I K} (hp : Holds z d P) :
    ∃ Q, Holds z d Q ∧ Prime Q := by
  obtain ⟨Q,hQ,hdiv,hread⟩ := prime_relation hp.1 hp.2.1
  exact ⟨Q,⟨hQ.ne_zero,hread,hp.2.2.of_dvd hp.1 hdiv⟩,hQ⟩

private theorem multiple {P Q : Form I K} (h : ∀ n P, Holds (y n) d P → ∀ i, P.degreeOf i = d i)
    (n : ℕ) (hp : Holds (y n) d P) (hq : InBox d Q) (hd : P ∣ Q) :
    ∃ c : K[X], Q = C c * P := by
  obtain ⟨A,rfl⟩ := hd
  by_cases ha : A = 0
  · exact ⟨0,by simp [ha]⟩
  have he (i : I) : degreeOf i A = 0 := by
    have := hq i
    rw [degreeOf_mul_eq hp.1 ha,h n P hp i] at this
    omega
  exact ⟨A.coeff 0, by rw [mul_comm P,← of_degrees_zero he]⟩

variable {m : ℕ} {x : ℕ → Fin (m+1) → K⟦X⟧}

theorem tight_exists
    (hs : ∀ n (P : Form (Fin m) K), read (x n ∘ Fin.succ) P = 0 → P = 0)
    (hex : ∃ n P, P ≠ 0 ∧ read (x n) P = 0) :
    ∃ d, Tight x d ∧ 0 < d 0 ∧ ∃ n P, Holds (x n) d P := by
  have h₀ : ∃ k, ∃ n P, P ≠ 0 ∧ read (x n) P = 0 ∧ P.degreeOf 0 = k := by
    obtain ⟨n,P,hp,he⟩ := hex
    exact ⟨_,n,P,hp,he,rfl⟩
  let k := Nat.find h₀
  have hk (n : ℕ) (P : Form (Fin (m+1)) K) (hp : P ≠ 0) (he : read (x n) P = 0) :
      k ≤ P.degreeOf 0 := Nat.find_min' h₀ ⟨n,P,hp,he,rfl⟩
  have h₁ : ∃ l, ∃ n P, P ≠ 0 ∧ read (x n) P = 0 ∧ P.degreeOf 0 = k ∧
      (∑ i, P.degreeOf i) = l := by
    obtain ⟨n,P,hp,he,hdeg⟩ := Nat.find_spec h₀
    exact ⟨_,n,P,hp,he,hdeg,rfl⟩
  obtain ⟨n,P,hp,he,hdeg,hsum⟩ := Nat.find_spec h₁
  let d (i : Fin (m+1)) := P.degreeOf i
  have hpos : 0 < d 0 := by
    by_contra! h
    obtain ⟨Q,rfl⟩ := skip_zero P (Nat.eq_zero_of_le_zero h)
    unfold read at he
    rw [eval₂Hom_rename] at he
    exact hp (by rw [hs n Q he,map_zero])
  have full : ∀ t F, Holds (x t) d F → ∀ i, F.degreeOf i = d i := by
    intro t F hf i
    have h₀' : F.degreeOf 0 = k := le_antisymm ((hf.2.2 0).trans hdeg.le) (hk _ _ hf.1 hf.2.1)
    have hle (j : Fin (m+1)) (_ : j ∈ univ) := hf.2.2 j
    apply (sum_eq_sum_iff_of_le hle).mp _ i (mem_univ i)
    exact le_antisymm (sum_le_sum hle) (hsum.le.trans
      (Nat.find_min' h₁ ⟨t,F,hf.1,hf.2.1,h₀',rfl⟩))
  refine ⟨d,⟨full,?_⟩,hpos,n,P,hp,he,inBox_self P⟩
  intro t F hf hprime G hg hg₀
  by_cases hz : G = 0
  · exact ⟨0,by simp [hz]⟩
  have hf₀ := full t F hf 0
  have hd := divides_at_minimum hprime hf.2.1 hg₀ (by rwa [hf₀])
    (hf₀.trans (full t G ⟨hz,hg₀,hg⟩ 0).symm)
    (fun B hb he => (hf₀.trans hdeg).le.trans (hk t B hb he))
  exact multiple full t hf hg hd

end TruthMines.GeometricFractions
