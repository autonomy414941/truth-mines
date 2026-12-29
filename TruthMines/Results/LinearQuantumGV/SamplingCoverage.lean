module
public import TruthMines.Results.LinearQuantumGV.RandomSparse
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

/-- Every row position in I misses the nonzero source support under one
balanced random sample. -/
theorem one_sample_miss_bound {d m : ℕ} (S : SamplingShape d m) (hd : 0<d)
    (I : Finset (Fin m)) (z : Word d) (η : ℝ) (hz : η*d≤(hammingNorm z : ℝ)) :
    fraction (fun σ : Equiv.Perm (Fin S.N) => ∀ i∈I, z (S.sample σ i)=0) ≤
      (1-η/2)^I.card := by
  classical
  let T : Finset (Fin d) := univ.filter fun j => z j=0
  let U : Finset (Fin d) := univ.filter fun j => z j≠0
  have hU : U.card = hammingNorm z := rfl
  have hcompl : (univ.filter fun b => S.source b∈T) =
      (univ.filter fun b => S.source b∈U)ᶜ := by
    ext b
    simp [T,U]
  have hhit := S.fiber_lower U
  have hη : η/2 ≤ (U.card : ℝ)/(2*d) := by
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    apply (le_div_iff₀ (show 0<2*(d:ℝ) by positivity)).2
    rw [hU]
    linarith
  have hbound : ((univ.filter fun b => S.source b∈T).card : ℝ)/S.N ≤ 1-η/2 := by
    have hUle : (univ.filter fun b => S.source b∈U).card ≤ S.N := by
      simpa using Finset.card_le_univ (univ.filter fun b => S.source b∈U)
    rw [hcompl,Finset.card_compl, Fintype.card_fin,Nat.cast_sub hUle]
    have hn : (S.N:ℝ)≠0 := by exact_mod_cast S.nonempty.ne'
    rw [sub_div,div_self hn]
    linarith [hη.trans hhit]
  have he : ∀ σ : Equiv.Perm (Fin S.N),
      (∀ i∈I, z (S.sample σ i)=0) ↔ (∀ i∈I,S.sample σ i∈T) := by
    simp [T]
  rw [fraction_congr he]
  exact (S.sample_fraction I T).trans (pow_le_pow_left₀ (by positivity) hbound _)

theorem all_samples_miss_bound {d m t : ℕ} (S : SamplingShape d m) (hd : 0<d)
    (I : Finset (Fin m)) (z : Word d) (η : ℝ)
    (hη : 0<η) (hη1 : η≤1) (hz : η*d≤(hammingNorm z : ℝ))
    (ht : (1-η/2)^t ≤ (1/2 : ℝ)^64) :
    fraction (fun p : SamplePerms S t => ∀ r : Fin t, ∀ i∈I, z (S.sample (p r) i)=0) ≤
      (1/2 : ℝ)^(64*I.card) := by
  classical
  rw [fraction_pi_event (J:=Fin t) (fun σ : Equiv.Perm (Fin S.N) => ∀ i∈I, z (S.sample σ i)=0)]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ((1-η/2)^I.card)^t := pow_le_pow_left₀ (fraction_nonneg _)
      (one_sample_miss_bound S hd I z η hz) _
    _ = ((1-η/2)^t)^I.card := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ (((1/2:ℝ)^64)^I.card) := pow_le_pow_left₀ (pow_nonneg (by linarith : 0≤1-η/2) _) ht _
    _ = _ := by rw [← pow_mul]

/-- With probability at least 1-2^(-7m), fewer than ceil(m/8) rows
are uncovered. -/
theorem uncovered_fraction {d m t : ℕ} (S : SamplingShape d m) (hd : 0<d)
    (z : Word d) (η : ℝ) (hη : 0<η) (hη1 : η≤1)
    (hz : η*d≤(hammingNorm z : ℝ)) (ht : (1-η/2)^t ≤ (1/2:ℝ)^64) :
    fraction (fun p : SamplePerms S t => (m+7)/8 ≤ ((coveredRows S p z)ᶜ).card) ≤
      (1/2:ℝ)^(7*m) := by
  classical
  let h := (m+7)/8
  let L : Finset (Finset (Fin m)) := (univ : Finset (Fin m)).powersetCard h
  have he : ∀ p : SamplePerms S t, h≤((coveredRows S p z)ᶜ).card →
      ∃ I∈L, ∀ r : Fin t, ∀ i∈I, z (S.sample (p r) i)=0 := by
    intro p hp
    obtain ⟨I,hsub,hcard⟩ := Finset.exists_subset_card_eq hp
    refine ⟨I,by simp [L,hcard],?_⟩
    intro r i hi
    have hn := Finset.mem_compl.mp (hsub hi)
    by_contra hne
    exact hn ((mem_coveredRows S p z i).2 ⟨r,hne⟩)
  calc
    _ ≤ fraction (fun p : SamplePerms S t => ∃ I∈L, ∀ r : Fin t, ∀ i∈I,
        z (S.sample (p r) i)=0) := fraction_mono he
    _ ≤ ∑ I∈L, fraction (fun p : SamplePerms S t => ∀ r : Fin t, ∀ i∈I,
        z (S.sample (p r) i)=0) := fraction_union_le L _
    _ ≤ ∑ _I∈L, (1/2:ℝ)^(8*m) := by
      apply Finset.sum_le_sum
      intro I hI
      have hcard : I.card=h := (Finset.mem_powersetCard.mp hI).2
      refine (all_samples_miss_bound S hd I z η hη hη1 hz ht).trans ?_
      rw [hcard]
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      dsimp [h]
      omega
    _ = (L.card:ℝ)*(1/2:ℝ)^(8*m) := by simp
    _ ≤ (2:ℝ)^m*(1/2:ℝ)^(8*m) := by
      gcongr
      have hL : L.card ≤ 2^m := by
        rw [Finset.card_powersetCard]
        simp [Nat.choose_le_two_pow,L]
      exact_mod_cast hL
    _ = _ := by
      rw [show 8*m=m+7*m by omega,pow_add]
      rw [← mul_assoc,← mul_pow]
      norm_num

theorem covered_card_lower {d m t : ℕ} (S : SamplingShape d m)
    (p : SamplePerms S t) (z : Word d)
    (h : ¬(m+7)/8 ≤ ((coveredRows S p z)ᶜ).card) :
    (7:ℝ)*m/8 ≤ (coveredRows S p z).card := by
  have hc : ((coveredRows S p z)ᶜ).card=m-(coveredRows S p z).card := by
    simp [Finset.card_compl]
  rw [hc] at h
  have hc' : (coveredRows S p z).card ≤ m := by
    simpa using Finset.card_le_univ (coveredRows S p z)
  have hh : 7*m ≤ 8*(coveredRows S p z).card := by omega
  have hh' : (7:ℝ)*m ≤ 8*(coveredRows S p z).card := by exact_mod_cast hh
  linarith

end TruthMines.Results.LinearQuantumGV
