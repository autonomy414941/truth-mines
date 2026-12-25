module

public import TruthMines.Results.AbcDensity.OptimizedTilt

/-!
# A second extraction of repeated factors

Writing u = y rad(y) h with y = u/rad(u) gives a pair (y,h)
which determines u. The component h accounts for the primes
occurring exactly once in u. A bound for the product of the
three radicals gives a useful constraint even when the product
of the u exceeds X.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {N n : ℕ} {u : RawTriple}

def rest (n : ℕ) := ABC.radical n / ABC.radical (excess n)

def rests (u : RawTriple) : RawTriple := (rest u.1, rest u.2.1, rest u.2.2)

lemma radicals_pos (u : RawTriple) : 0 < volume (radicals u) :=
  mul_pos (mul_pos (rad_pos _) (rad_pos _)) (rad_pos _)

lemma rest_radical (hn : 0 < n) :
    ABC.radical (excess n) * rest n = ABC.radical n := by
  apply Nat.mul_div_cancel'
  simp only [ABC.radical_eq]
  exact UniqueFactorizationMonoid.radical_dvd_radical ⟨_,(excess_radical n).symm⟩ hn.ne'

lemma rest_pos (hn : 0 < n) : 0 < rest n := by
  refine Nat.pos_of_ne_zero ?_
  intro h
  have he := rest_radical hn
  rw [h,mul_zero] at he
  exact (rad_pos _).ne he

lemma rest_le (hn : 0 < n) : rest n ≤ n := by
  refine (Nat.div_le_self _ _).trans ?_
  rw [ABC.radical_eq]
  exact Nat.radical_le_self_iff.mpr hn.ne'

lemma rest_split (hu : u ∈ cube N) :
    volume (radicals (repeats u)) * volume (rests u) = volume (radicals u) := by
  obtain ⟨ha,hb,hc⟩ := cube_pos hu
  simp only [volume,repeats,radicals,rests]
  rw [show ABC.radical (excess u.1) * ABC.radical (excess u.2.1) *
      ABC.radical (excess u.2.2) * (rest u.1 * rest u.2.1 * rest u.2.2) =
    ABC.radical (excess u.1) * rest u.1 * (ABC.radical (excess u.2.1) * rest u.2.1) *
      (ABC.radical (excess u.2.2) * rest u.2.2) by ring]
  simp only [rest_radical ha,rest_radical hb,rest_radical hc]

lemma restored (hn : 0 < n) : modulus (excess n) * rest n = n := by
  rw [modulus,mul_assoc,rest_radical hn,excess_radical]

lemma pair_injective (N : ℕ) : Set.InjOn (fun u => (repeats u,rests u)) (cube N) := by
  let f (z : RawTriple × RawTriple) : RawTriple :=
    (modulus z.1.1 * z.2.1, modulus z.1.2.1 * z.2.2.1, modulus z.1.2.2 * z.2.2.2)
  have he (u) (hu : u ∈ cube N) : f (repeats u,rests u) = u := by
    obtain ⟨ha,hb,hc⟩ := cube_pos hu
    simp only [f,repeats,rests,restored ha,restored hb,restored hc]
  intro u hu v hv h
  exact (he u hu).symm.trans ((congrArg f h).trans (he v hv))

lemma cube_repeat (hu : u ∈ cube N) : repeats u ∈ cube N ∧ rests u ∈ cube N := by
  obtain ⟨ha,hb,hc⟩ := cube_pos hu
  simp only [cube,mem_product,mem_Icc] at hu
  simp only [cube,repeats,rests,mem_product,mem_Icc]
  exact ⟨⟨⟨excess_pos ha,(excess_le _).trans hu.1.2⟩,
          ⟨excess_pos hb,(excess_le _).trans hu.2.1.2⟩,
          ⟨excess_pos hc,(excess_le _).trans hu.2.2.2⟩⟩,
    ⟨rest_pos ha,(rest_le ha).trans hu.1.2⟩,
    ⟨rest_pos hb,(rest_le hb).trans hu.2.1.2⟩,
    ⟨rest_pos hc,(rest_le hc).trans hu.2.2.2⟩⟩

lemma cube_volume (hu : u ∈ cube N) : 0 < volume u := by
  obtain ⟨ha,hb,hc⟩ := cube_pos hu
  exact mul_pos (mul_pos ha hb) hc

end TruthMines.Results.AbcDensity
