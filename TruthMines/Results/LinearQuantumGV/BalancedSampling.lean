module
public import TruthMines.Results.LinearQuantumGV.PermutationSampling
public import TruthMines.Results.LinearQuantumGV.SparseMaps
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset

/-- The finite set of nearly balanced buckets, before permuting the
sampling positions. Every source has q full copies and at most one extra copy. -/
abbrev BucketDomain (d q r : ℕ) := (Fin q × Fin d) ⊕ Fin r

def bucketProjection {d q r : ℕ} (hr : r ≤ d) : BucketDomain d q r → Fin d :=
  Sum.elim Prod.snd (Fin.castLE hr)

noncomputable def BucketDomain.fiberFinset {d q r : ℕ} (hr : r ≤ d)
    (S : Finset (Fin d)) : Finset (BucketDomain d q r) := by
  classical exact univ.filter fun b => bucketProjection hr b ∈ S

private def bucketFiberEquiv {d q r : ℕ} (hr : r ≤ d) (S : Finset (Fin d)) :
    {b : BucketDomain d q r // bucketProjection hr b ∈ S} ≃
      (Fin q × S) ⊕ {i : Fin r // Fin.castLE hr i ∈ S} where
  toFun := fun ⟨b,hb⟩ => match b with
    | .inl (i,j) => .inl (i,⟨j,hb⟩)
    | .inr j => .inr ⟨j,hb⟩
  invFun := fun x => match x with
    | .inl (i,j) => ⟨.inl (i,j.1),j.2⟩
    | .inr j => ⟨.inr j.1,j.2⟩
  left_inv := by
    rintro ⟨b,hb⟩
    cases b <;> rfl
  right_inv := by
    intro b
    cases b <;> rfl

theorem bucket_fiber_count {d q r : ℕ} (hr : r ≤ d) (S : Finset (Fin d)) :
    (BucketDomain.fiberFinset (q := q) hr S).card =
      q*S.card + Fintype.card {i : Fin r // Fin.castLE hr i ∈ S} := by
  classical
  calc
    _ = Fintype.card {b : BucketDomain d q r // bucketProjection hr b ∈ S} := by
      rw [Fintype.card_subtype]
      congr 1
    _ = _ := by
      rw [Fintype.card_congr (bucketFiberEquiv (q:=q) hr S)]
      simp [Fintype.card_sum,Fintype.card_prod]

theorem bucket_fiber_lower {d q r : ℕ} (hr : r ≤ d) (S : Finset (Fin d)) :
    q*S.card ≤ (BucketDomain.fiberFinset (q := q) hr S).card := by
  rw [bucket_fiber_count]
  omega

theorem bucket_fiber_upper {d q r : ℕ} (hr : r ≤ d) (S : Finset (Fin d)) :
    (BucketDomain.fiberFinset (q := q) hr S).card ≤ (q+1)*S.card := by
  classical
  let e : {i : Fin r // Fin.castLE hr i ∈ S} ↪ S :=
    ⟨fun i => ⟨Fin.castLE hr i.1,i.2⟩,
      fun i j h => Subtype.ext (Fin.ext (congrArg (fun k : S => k.1.val) h))⟩
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_coe] at h
  rw [bucket_fiber_count,Nat.add_mul,one_mul]
  omega

/-- Balanced sampling from d source coordinates at m row positions. -/
structure SamplingShape (d m : ℕ) where
  N : ℕ
  source : Fin N → Fin d
  rows : Fin m ↪ Fin N
  nonempty : 0 < N
  fiber_upper : ∀ S : Finset (Fin d),
    ((univ.filter fun b => source b ∈ S).card : ℝ) / N ≤ 2*S.card/(d : ℝ)
  fiber_lower : ∀ S : Finset (Fin d),
    (S.card : ℝ)/(2*d) ≤ ((univ.filter fun b => source b ∈ S).card : ℝ)/N
  max_fiber : ∀ i : Fin d, (univ.filter fun b => source b = i).card ≤ N/d+1
  N_eq : N = max d m

noncomputable def balancedShape (d m : ℕ) (hd : 0 < d) : SamplingShape d m := by
  classical
  let N := max d m
  let q := N/d
  let r := N%d
  have hr : r ≤ d := (Nat.mod_lt N hd).le
  have hq : 1 ≤ q := Nat.div_pos (le_max_left _ _) hd
  have hcard : Fintype.card (BucketDomain d q r) = N := by
    simp [BucketDomain,q,r,N,Nat.div_add_mod,Nat.mul_comm]
  let e : Fin N ≃ BucketDomain d q r := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let source : Fin N → Fin d := bucketProjection hr ∘ e
  have hN : 0 < N := hd.trans_le (le_max_left _ _)
  have hqd : q*d ≤ N := Nat.div_mul_le_self N d
  have hNd : N ≤ (q+1)*d := by
    have h := Nat.div_add_mod N d
    have h' := Nat.mod_lt N hd
    have h'': q*d+r=N := by simpa [q,r,Nat.mul_comm] using h
    rw [Nat.add_mul,one_mul]
    omega
  have hcount (S : Finset (Fin d)) :
      (univ.filter fun b => source b ∈ S).card = (BucketDomain.fiberFinset (q := q) hr S).card := by
    apply Finset.card_bij (fun b _ => e b)
    · intro b hb
      simpa [source,BucketDomain.fiberFinset,Function.comp_def] using hb
    · intro b _ c _ h
      exact e.injective h
    · intro b hb
      refine ⟨e.symm b,?_, e.apply_symm_apply b⟩
      simpa [source,BucketDomain.fiberFinset,Function.comp_def] using hb
  refine ⟨N,source,Fin.castLEEmb (le_max_right _ _),hN,?_,?_,?_,rfl⟩
  · intro S
    rw [hcount]
    have hU := bucket_fiber_upper (q := q) hr S
    have hU' : ((BucketDomain.fiberFinset (q := q) hr S).card : ℝ) ≤ (q+1 : ℝ)*S.card := by
      exact_mod_cast hU
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    apply (div_le_div_iff₀ hN' hd').2
    calc
      _ ≤ ((q+1 : ℝ)*S.card)*d := by gcongr
      _ ≤ (2*(q : ℝ))*S.card*d := by gcongr; linarith
      _ ≤ 2*S.card*N := by
        have hqd' : (q : ℝ)*d ≤ N := by exact_mod_cast hqd
        nlinarith [mul_nonneg (show 0 ≤ (S.card : ℝ) by positivity) (sub_nonneg.mpr hqd')]
  · intro S
    rw [hcount]
    have hL := bucket_fiber_lower (q := q) hr S
    have hL' : (q : ℝ)*S.card ≤ (BucketDomain.fiberFinset (q := q) hr S).card := by
      exact_mod_cast hL
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    apply (div_le_div_iff₀ (by positivity : 0 < 2*(d : ℝ)) hN').2
    have hNd' : (N : ℝ) ≤ (q+1 : ℝ)*d := by exact_mod_cast hNd
    calc
      _ ≤ (S.card : ℝ)*((q+1 : ℝ)*d) := by gcongr
      _ ≤ (S.card : ℝ)*(2*(q : ℝ)*d) := by gcongr; linarith
      _ ≤ _ := by nlinarith
  · intro i
    have h := bucket_fiber_upper (q := q) hr ({i} : Finset (Fin d))
    have he : (univ.filter fun b => source b = i) = univ.filter fun b => source b ∈ ({i} : Finset (Fin d)) := by
      ext b; simp
    rw [he,hcount]
    simpa [q] using h

def SamplingShape.sample {d m : ℕ} (S : SamplingShape d m)
    (σ : Equiv.Perm (Fin S.N)) (i : Fin m) : Fin d :=
  S.source (σ (S.rows i))

theorem SamplingShape.sample_fraction {d m : ℕ} (S : SamplingShape d m)
    (I : Finset (Fin m)) (T : Finset (Fin d)) :
    fraction (fun σ : Equiv.Perm (Fin S.N) => ∀ i ∈ I, S.sample σ i ∈ T) ≤
      (((univ.filter fun b => S.source b ∈ T).card : ℝ) / S.N)^I.card := by
  classical
  letI : Nonempty (Fin S.N) := ⟨⟨0,S.nonempty⟩⟩
  have heq : ∀ σ : Equiv.Perm (Fin S.N),
      (∀ i ∈ I, S.sample σ i ∈ T) ↔ mapsFinsetInto (I.map S.rows)
        (univ.filter fun b => S.source b ∈ T) σ := by
    intro σ
    simp [mapsFinsetInto,SamplingShape.sample,Finset.mem_map]
  rw [fraction_congr heq]
  simpa using fraction_perm_image_subset (I.map S.rows)
        (univ.filter fun b => S.source b ∈ T)

theorem SamplingShape.sample_fiber_bound {d m : ℕ} (S : SamplingShape d m)
    (σ : Equiv.Perm (Fin S.N)) (j : Fin d) :
    (univ.filter fun i => S.sample σ i = j).card ≤ S.N/d+1 := by
  classical
  let e : {i : Fin m // S.sample σ i = j} ↪ {b : Fin S.N // S.source b = j} :=
    ⟨fun i => ⟨σ (S.rows i.1), i.2⟩,
      fun i i' h => Subtype.ext (S.rows.injective (σ.injective (congrArg Subtype.val h)))⟩
  have h := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_subtype] at h
  exact h.trans (S.max_fiber j)

end TruthMines.Results.LinearQuantumGV
