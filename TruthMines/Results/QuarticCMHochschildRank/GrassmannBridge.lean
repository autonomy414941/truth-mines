module

public import TruthMines.Results.QuarticCMHochschildRank.Basic

/-!
# Explicit Grassmann Bitmask Model and Even-Form Centrality for `DolbeaultCohomology`

This file constructs the explicit `2^(2d)`-dimensional Grassmann coordinate space
`GrassmannSpace K (2 * d) = (Fin (2 * d) → Bool) → K` together with creation operators
`grassCreate`, annihilation operators `grassAnnihilate`, the canonical `K`-algebra representation
`dolbeaultToGrassmannEnd : DolbeaultCohomology K d →ₐ[K] Module.End K (GrassmannSpace K (2 * d))`,
and even-degree centrality `exterior_pair_central` in `ExteriorAlgebra K M`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open scoped BigOperators ExteriorAlgebra

/-- Boolean bitmask on `N` ordered Grassmann generators. -/
abbrev BitMask (N : ℕ) : Type := Fin N → Bool

/-- Free `K`-module of functions `BitMask N → K` of rank `2^N`. -/
abbrev GrassmannSpace (K : Type*) (N : ℕ) : Type _ := BitMask N → K

section GrassmannOperators

variable {K : Type*} [CommRing K] {N : ℕ}

/-- Empty bitmask `∅` (all `false`). -/
def emptyMask (N : ℕ) : BitMask N := fun _ => false

/-- Standard basis vector `e_s` at mask `s : BitMask N`. -/
def grassBasis (K : Type*) [CommRing K] {N : ℕ} (s : BitMask N) : GrassmannSpace K N :=
  fun m => if m = s then 1 else 0

/-- Number of active bits strictly below `i` in `m`. -/
def countBelow {N : ℕ} (i : Fin N) (m : BitMask N) : ℕ :=
  (Finset.univ.filter fun j : Fin N => j < i ∧ m j = true).card

lemma countBelow_update_self {N : ℕ} (i : Fin N) (m : BitMask N) (b : Bool) :
    countBelow i (Function.update m i b) = countBelow i m := by
  dsimp [countBelow]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hji, hj⟩ <;> refine ⟨hji, ?_⟩
  · rwa [Function.update_of_ne (ne_of_lt hji)] at hj
  · rwa [Function.update_of_ne (ne_of_lt hji)]

lemma countBelow_update_gt {N : ℕ} {i j : Fin N} (hij : i < j) (m : BitMask N) (b : Bool) :
    countBelow i (Function.update m j b) = countBelow i m := by
  dsimp [countBelow]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hki, hk⟩ <;> refine ⟨hki, ?_⟩
  · rwa [Function.update_of_ne (ne_of_lt (lt_trans hki hij))] at hk
  · rwa [Function.update_of_ne (ne_of_lt (lt_trans hki hij))]

lemma countBelow_update_lt_false {N : ℕ} {i j : Fin N} (hij : i < j) (m : BitMask N)
    (hmi : m i = true) :
    countBelow j m = countBelow j (Function.update m i false) + 1 := by
  dsimp [countBelow]
  have hmem : i ∈ Finset.univ.filter (fun k : Fin N => k < j ∧ m k = true) := by
    simp [hij, hmi]
  rw [← Finset.card_erase_add_one hmem]
  congr 2
  ext k
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki]

/-- Creation operator `L_i` on `GrassmannSpace K N` corresponding to left exterior multiplication
by the `i`-th generator. -/
def grassCreate (i : Fin N) : Module.End K (GrassmannSpace K N) where
  toFun f m :=
    if m i = true then
      ((-1 : K) ^ countBelow i m) * f (Function.update m i false)
    else 0
  map_add' f g := by
    ext m; dsimp
    split_ifs <;> ring
  map_smul' c f := by
    ext m; dsimp
    split_ifs <;> simp [mul_left_comm]

/-- Annihilation operator `A_i` on `GrassmannSpace K N` corresponding to left interior contraction
by the `i`-th dual generator. -/
def grassAnnihilate (i : Fin N) : Module.End K (GrassmannSpace K N) where
  toFun f m :=
    if m i = false then
      ((-1 : K) ^ countBelow i m) * f (Function.update m i true)
    else 0
  map_add' f g := by
    ext m; dsimp
    split_ifs <;> ring
  map_smul' c f := by
    ext m; dsimp
    split_ifs <;> simp [mul_left_comm]

@[simp]
lemma grassCreate_apply (i : Fin N) (f : GrassmannSpace K N) (m : BitMask N) :
    grassCreate i f m =
      if m i = true then ((-1 : K) ^ countBelow i m) * f (Function.update m i false) else 0 := rfl

@[simp]
lemma grassAnnihilate_apply (i : Fin N) (f : GrassmannSpace K N) (m : BitMask N) :
    grassAnnihilate i f m =
      if m i = false then ((-1 : K) ^ countBelow i m) * f (Function.update m i true) else 0 := rfl

lemma grassCreate_sq_zero (i : Fin N) :
    (grassCreate i : Module.End K (GrassmannSpace K N)) * grassCreate i = 0 := by
  refine LinearMap.ext fun f => funext fun m => ?_
  change grassCreate i (grassCreate i f) m = 0
  rw [grassCreate_apply]
  split_ifs with hmi
  · simp
  · rfl

lemma grassCreate_anticomm {i j : Fin N} (hij : i ≠ j) :
    (grassCreate i : Module.End K (GrassmannSpace K N)) * grassCreate j +
      grassCreate j * grassCreate i = 0 := by
  wlog hlt : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
    rw [add_comm]
    exact this hij.symm hji
  refine LinearMap.ext fun f => funext fun m => ?_
  change grassCreate i (grassCreate j f) m + grassCreate j (grassCreate i f) m = 0
  simp only [grassCreate_apply]
  by_cases hmi : m i = true
  · by_cases hmj : m j = true
    · have hm'j : Function.update m i false j = true := by
        rw [Function.update_of_ne hij.symm]; exact hmj
      have hm''i : Function.update m j false i = true := by
        rw [Function.update_of_ne hij]; exact hmi
      have hupd : Function.update (Function.update m i false) j false =
          Function.update (Function.update m j false) i false :=
        Function.update_comm hij false false m
      rw [ite_eq_left hmi, ite_eq_left hm'j, ite_eq_left hmj, ite_eq_left hm''i, hupd,
        countBelow_update_gt hlt m false]
      have hcnt := countBelow_update_lt_false hlt m hmi
      rw [hcnt, pow_succ]
      ring
    · have hm'j : Function.update m i false j = false := by
        rw [Function.update_of_ne hij.symm]; simpa using hmj
      simp [hmi, hmj, hm'j]
  · have hm''i : Function.update m j false i = false := by
      rw [Function.update_of_ne hij]; simpa using hmi
    simp [hmi, hm''i]

lemma grassCreate_sum_sq_zero (c : Fin N → K) :
    (∑ i : Fin N, c i • (grassCreate i : Module.End K (GrassmannSpace K N))) *
      (∑ j : Fin N, c j • grassCreate j) = 0 := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hdiag : ∀ i : Fin N, (c i * c i) • (grassCreate i * grassCreate i :
      Module.End K (GrassmannSpace K N)) = 0 := by
    intro i; rw [grassCreate_sq_zero, smul_zero]
  classical
  have hsplit : ∀ i : Fin N,
      (∑ j : Fin N, (c i * c j) • (grassCreate i * grassCreate j :
        Module.End K (GrassmannSpace K N))) =
      (∑ j ∈ Finset.univ.filter (fun j => i < j),
        (c i * c j) • (grassCreate i * grassCreate j)) +
      (∑ j ∈ Finset.univ.filter (fun j => j < i),
        (c i * c j) • (grassCreate i * grassCreate j)) := by
    intro i
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
    have hne : j = i := by
      by_contra hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      · exact hj (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
    subst hne
    exact hdiag j
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j < i),
        (c i * c j) • (grassCreate i * grassCreate j : Module.End K (GrassmannSpace K N))) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (c i * c j) • (grassCreate j * grassCreate i)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h; rfl
    · rintro ⟨i, j⟩ hp
      refine ⟨⟨j, i⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · rintro ⟨i, j⟩ _
      dsimp
      rw [mul_comm (c i) (c j)]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
  rw [← smul_add, grassCreate_anticomm hij, smul_zero]

lemma grassCreate_grassBasis (i : Fin N) (s : BitMask N) :
    grassCreate (K := K) i (grassBasis K s) =
      if s i = true then 0
      else ((-1 : K) ^ countBelow i s) • grassBasis K (Function.update s i true) := by
  funext m
  rw [grassCreate_apply]
  by_cases hsi : s i = true
  · rw [ite_eq_left hsi]
    simp only [Pi.zero_apply]
    by_cases hmi : m i = true
    · rw [ite_eq_left hmi]
      have hne : Function.update m i false ≠ s := by
        intro h; have := congrFun h i; simp [hsi] at this
      simp [grassBasis, hne]
    · rw [ite_eq_right hmi]
  · rw [ite_eq_right hsi]
    have hsif : s i = false := Bool.eq_false_iff.mpr hsi
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hmi : m i = true
    · rw [ite_eq_left hmi]
      have heq : (Function.update m i false = s) ↔ (m = Function.update s i true) := by
        constructor <;> intro h <;> funext k
        · by_cases hki : k = i
          · subst hki; simp [hmi]
          · have hk := congrFun h k
            simpa [Function.update_of_ne hki] using hk
        · by_cases hki : k = i
          · subst hki; simp [hsif]
          · have hk := congrFun h k
            simpa [Function.update_of_ne hki] using hk
      by_cases h2 : m = Function.update s i true
      · simp [grassBasis, h2, hsif, countBelow_update_self]
      · have h1 : Function.update m i false ≠ s := fun h => h2 (heq.mp h)
        simp [grassBasis, h1, h2]
    · rw [ite_eq_right hmi]
      have hne : m ≠ Function.update s i true := by
        intro h; have := congrFun h i; simp [hmi] at this
      simp [grassBasis, hne]

lemma grassAnnihilate_grassCreate_anticomm (i j : Fin N) :
    (grassAnnihilate i : Module.End K (GrassmannSpace K N)) * grassCreate j +
      grassCreate j * grassAnnihilate i =
    if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    refine LinearMap.ext fun f => funext fun m => ?_
    change grassAnnihilate i (grassCreate i f) m + grassCreate i (grassAnnihilate i f) m = f m
    simp only [grassAnnihilate_apply, grassCreate_apply]
    have hsign : ((-1 : K) ^ countBelow i m) * ((-1 : K) ^ countBelow i m) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    by_cases hmi : m i = true
    · have hmf : ¬ m i = false := by simp [hmi]
      have hu : Function.update (Function.update m i false) i true = m := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [hmi]
        · simp [Function.update_of_ne hki]
      rw [ite_eq_right hmf, zero_add, ite_eq_left hmi, countBelow_update_self]
      have hfls : Function.update m i false i = false := by simp
      rw [ite_eq_left hfls, hu, ← mul_assoc, hsign, one_mul]
    · have hmf : m i = false := Bool.eq_false_iff.mpr hmi
      have hu : Function.update (Function.update m i true) i false = m := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [hmf]
        · simp [Function.update_of_ne hki]
      rw [ite_eq_left hmf, ite_eq_right hmi, add_zero]
      have htru : Function.update m i true i = true := by simp
      rw [ite_eq_left htru, countBelow_update_self, hu, ← mul_assoc, hsign, one_mul]
  · rw [ite_eq_right hij]
    have hji : j ≠ i := Ne.symm hij
    refine LinearMap.ext fun f => funext fun m => ?_
    change grassAnnihilate i (grassCreate j f) m + grassCreate j (grassAnnihilate i f) m = 0
    simp only [grassAnnihilate_apply, grassCreate_apply]
    by_cases hmi : m i = false
    · by_cases hmj : m j = true
      · have hm'j : Function.update m i true j = true := by
          rw [Function.update_of_ne hji]; exact hmj
        have hm''i : Function.update m j false i = false := by
          rw [Function.update_of_ne hij]; exact hmi
        have hupd : Function.update (Function.update m i true) j false =
            Function.update (Function.update m j false) i true :=
          Function.update_comm hij true false m
        rw [ite_eq_left hmi, ite_eq_left hm'j, ite_eq_left hmj, ite_eq_left hm''i, hupd]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hc1 : countBelow j (Function.update m i true) = countBelow j m + 1 := by
            have h := countBelow_update_lt_false hlt (Function.update m i true) (by simp)
            have hu : Function.update (Function.update m i true) i false = m := by
              funext k
              by_cases hki : k = i
              · subst hki; simp [hmi]
              · simp [Function.update_of_ne hki]
            rwa [hu] at h
          rw [hc1, countBelow_update_gt hlt m false, pow_succ]
          ring
        · rw [countBelow_update_gt hgt m true, countBelow_update_lt_false hgt m hmj, pow_succ]
          ring
      · have hm'j : Function.update m i true j = false := by
          rw [Function.update_of_ne hji]; simpa using hmj
        simp [hmi, hmj, hm'j]
    · have hmit : m i = true := by cases h : m i <;> simp_all
      have hm''i : Function.update m j false i = true := by
        rw [Function.update_of_ne hij]; exact hmit
      simp [hmit, hm''i]

end GrassmannOperators

section DolbeaultGrassmannEquiv

variable {K : Type*} [CommRing K] {d : ℕ}

/-- `k`-th basis vector of `CotangentSpace K d`: indices `0 .. d-1` are holomorphic `(1,0)` and
indices `d .. 2d-1` are antiholomorphic `(0,1)`. -/
def cotangentStdVec (d : ℕ) (k : Fin (2 * d)) : CotangentSpace K d :=
  if hk : k.val < d then
    (Pi.single ⟨k.val, hk⟩ (1 : K), 0)
  else
    (0, Pi.single ⟨k.val - d, by omega⟩ (1 : K))

/-- `k`-th coordinate of `v ∈ CotangentSpace K d`. -/
def cotangentCoord (v : CotangentSpace K d) (k : Fin (2 * d)) : K :=
  if hk : k.val < d then v.1 ⟨k.val, hk⟩ else v.2 ⟨k.val - d, by omega⟩

lemma cotangent_eq_sum_stdVec (v : CotangentSpace K d) :
    v = ∑ k : Fin (2 * d), cotangentCoord v k • cotangentStdVec d k := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
    · have hi : (⟨i.val, by omega⟩ : Fin (2 * d)).val < d := i.isLt
      simp [cotangentCoord, cotangentStdVec, hi]
    · intro k _ hk
      by_cases hkd : k.val < d
      · have hne : i ≠ ⟨k.val, hkd⟩ := by
          intro h; apply hk; ext; exact (congrArg Fin.val h).symm
        simp [cotangentStdVec, hkd, Pi.single_eq_of_ne hne]
      · simp [cotangentStdVec, hkd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨d + i.val, by omega⟩]
    · have hi : ¬ (⟨d + i.val, by omega⟩ : Fin (2 * d)).val < d := by simp
      simp [cotangentCoord, cotangentStdVec, hi]
    · intro k _ hk
      by_cases hkd : k.val < d
      · simp [cotangentStdVec, hkd]
      · have hne : i ≠ ⟨k.val - d, by omega⟩ := by
          intro h; apply hk; ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
        simp [cotangentStdVec, hkd, Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Linear map `CotangentSpace K d →ₗ[K] End_K(GrassmannSpace K (2 * d))` sending basis generators
to `grassCreate k`. -/
def cotangentToGrassmannGen (K : Type*) [CommRing K] (d : ℕ) :
    CotangentSpace K d →ₗ[K] Module.End K (GrassmannSpace K (2 * d)) where
  toFun v := ∑ k : Fin (2 * d), cotangentCoord v k • grassCreate k
  map_add' u v := by
    have hc : ∀ k, cotangentCoord (u + v) k = cotangentCoord u k + cotangentCoord v k := by
      intro k; dsimp [cotangentCoord]; split_ifs <;> rfl
    simp_rw [hc, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    have hc : ∀ k, cotangentCoord (c • v) k = c * cotangentCoord v k := by
      intro k; dsimp [cotangentCoord]; split_ifs <;> rfl
    simp_rw [hc, RingHom.id_apply, mul_smul, ← Finset.smul_sum]

lemma cotangentToGrassmannGen_sq_zero (v : CotangentSpace K d) :
    cotangentToGrassmannGen K d v * cotangentToGrassmannGen K d v = 0 :=
  grassCreate_sum_sq_zero (cotangentCoord v)

/-- Canonical `K`-algebra representation of `DolbeaultCohomology K d` on
`GrassmannSpace K (2 * d)`. -/
def dolbeaultToGrassmannEnd (K : Type*) [CommRing K] (d : ℕ) :
    DolbeaultCohomology K d →ₐ[K] Module.End K (GrassmannSpace K (2 * d)) :=
  ExteriorAlgebra.lift K ⟨cotangentToGrassmannGen K d, cotangentToGrassmannGen_sq_zero⟩

/-- Explicit Grassmann coordinate map `DolbeaultCohomology K d →ₗ[K] GrassmannSpace K (2 * d)`. -/
def toGrassmann (K : Type*) [CommRing K] (d : ℕ) :
    DolbeaultCohomology K d →ₗ[K] GrassmannSpace K (2 * d) where
  toFun ω := dolbeaultToGrassmannEnd K d ω (grassBasis K (emptyMask (2 * d)))
  map_add' x y := by simp
  map_smul' c x := by simp

lemma toGrassmann_mul (ω₁ ω₂ : DolbeaultCohomology K d) :
    toGrassmann K d (ω₁ * ω₂) = dolbeaultToGrassmannEnd K d ω₁ (toGrassmann K d ω₂) := by
  simp [toGrassmann, map_mul]

lemma dolbeaultToGrassmannEnd_stdVec (k : Fin (2 * d)) :
    dolbeaultToGrassmannEnd K d (ExteriorAlgebra.ι K (cotangentStdVec d k)) = grassCreate k := by
  rw [dolbeaultToGrassmannEnd, ExteriorAlgebra.lift_ι_apply]
  dsimp [cotangentToGrassmannGen]
  rw [Finset.sum_eq_single k]
  · have h1 : cotangentCoord (cotangentStdVec (K := K) d k) k = 1 := by
      dsimp [cotangentCoord, cotangentStdVec]
      split_ifs <;> simp
    rw [h1, one_smul]
  · intro j _ hjk
    have h0 : cotangentCoord (cotangentStdVec (K := K) d k) j = 0 := by
      dsimp [cotangentCoord, cotangentStdVec]
      by_cases hkd : k.val < d <;> by_cases hjd : j.val < d
      · have hne : (⟨j.val, hjd⟩ : Fin d) ≠ ⟨k.val, hkd⟩ := by
          intro h
          apply hjk
          ext
          exact congrArg (Fin.val (n := d)) h
        simp [hkd, hjd, Pi.single_eq_of_ne hne]
      · simp [hkd, hjd]
      · simp [hkd, hjd]
      · have hne : (⟨j.val - d, by omega⟩ : Fin d) ≠ ⟨k.val - d, by omega⟩ := by
          intro h
          apply hjk
          ext
          have hv := congrArg (Fin.val (n := d)) h
          dsimp at hv
          omega
        simp [hkd, hjd, Pi.single_eq_of_ne hne]
    rw [h0, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

end DolbeaultGrassmannEquiv

section EvenCentrality

variable {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]

lemma exterior_ι_anticomm (x y : M) :
    ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y =
      -(ExteriorAlgebra.ι K y * ExteriorAlgebra.ι K x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := K) (x + y)
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Every product of two degree-1 generators `ι x * ι y` lies in the center of
`ExteriorAlgebra K M`. -/
theorem exterior_pair_central (x y : M) (z : ExteriorAlgebra K M) :
    (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) * z =
      z * (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r =>
      rw [Algebra.commutes]
  | add z₁ z₂ hz₁ hz₂ =>
      rw [mul_add, add_mul, hz₁, hz₂]
  | ι_mul z w hz =>
      let zE : ExteriorAlgebra K M := z
      change (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) * (ExteriorAlgebra.ι K w * zE) =
        (ExteriorAlgebra.ι K w * zE) * (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y)
      have hz' : (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) * zE =
          zE * (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) := hz
      have hcomm : (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) * ExteriorAlgebra.ι K w =
          ExteriorAlgebra.ι K w * (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) := by
        rw [mul_assoc, exterior_ι_anticomm (K := K) (M := M) y w, mul_neg, ← mul_assoc,
          exterior_ι_anticomm (K := K) (M := M) x w, neg_mul, neg_neg, mul_assoc]
      rw [← mul_assoc (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y), hcomm,
        mul_assoc (ExteriorAlgebra.ι K w), hz', ← mul_assoc]

end EvenCentrality

section TwoSidedGrassmannIsomorphism

variable {K : Type*} [CommRing K] {d : ℕ}

/-- Mask keeping bits of `m` at indices `≥ r` and zeroing bits `< r`. -/
def maskAbove (N r : ℕ) (m : BitMask N) : BitMask N :=
  fun k => if r ≤ k.val then m k else false

/-- `k`-th standard degree-1 exterior generator in `DolbeaultCohomology K d`. -/
def stdExtGen (K : Type*) [CommRing K] (d : ℕ) (k : Fin (2 * d)) : DolbeaultCohomology K d :=
  ExteriorAlgebra.ι K (cotangentStdVec d k)

/-- Ordered suffix exterior monomial over the last `t` indices `2d - t .. 2d - 1`. -/
def monomialSuffix (K : Type*) [CommRing K] (d : ℕ) (m : BitMask (2 * d)) :
    ∀ t : ℕ, t ≤ 2 * d → DolbeaultCohomology K d
  | 0, _ => 1
  | t + 1, ht =>
      let idx : Fin (2 * d) := ⟨2 * d - (t + 1), by omega⟩
      let rest := monomialSuffix K d m t (by omega)
      if m idx = true then stdExtGen K d idx * rest else rest

/-- Ordered exterior basis monomial `e_{i₁} * ⋯ * e_{i_r}` (`i₁ < ⋯ < i_r`) for `m : BitMask (2 * d)`. -/
def monomialOfMask (K : Type*) [CommRing K] (d : ℕ) (m : BitMask (2 * d)) :
    DolbeaultCohomology K d :=
  monomialSuffix K d m (2 * d) (le_refl _)

lemma monomialSuffix_congr {m₁ m₂ : BitMask (2 * d)} {t : ℕ} (ht : t ≤ 2 * d)
    (heq : ∀ k : Fin (2 * d), 2 * d - t ≤ k.val → m₁ k = m₂ k) :
    monomialSuffix K d m₁ t ht = monomialSuffix K d m₂ t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
      dsimp [monomialSuffix]
      have hidx : m₁ ⟨2 * d - (t + 1), by omega⟩ = m₂ ⟨2 * d - (t + 1), by omega⟩ :=
        heq ⟨2 * d - (t + 1), by omega⟩ (le_refl _)
      have hrest : monomialSuffix K d m₁ t (by omega) = monomialSuffix K d m₂ t (by omega) :=
        ih (by omega) (fun k hk => heq k (by omega))
      rw [hidx, hrest]

lemma toGrassmann_one :
    toGrassmann K d 1 = grassBasis K (emptyMask (2 * d)) := by
  simp [toGrassmann, map_one]

lemma toGrassmann_monomialSuffix (m : BitMask (2 * d)) :
    ∀ (t : ℕ) (ht : t ≤ 2 * d),
      toGrassmann K d (monomialSuffix K d m t ht) =
        grassBasis K (maskAbove (2 * d) (2 * d - t) m)
  | 0, _ => by
      have hempty : maskAbove (2 * d) (2 * d - 0) m = emptyMask (2 * d) := by
        funext k
        have hk : ¬ 2 * d ≤ k.val := not_le.mpr k.isLt
        simp [maskAbove, emptyMask, hk]
      rw [hempty]
      exact toGrassmann_one
  | t + 1, ht => by
      dsimp [monomialSuffix]
      let idx : Fin (2 * d) := ⟨2 * d - (t + 1), by omega⟩
      have ih := toGrassmann_monomialSuffix m t (by omega)
      let s : BitMask (2 * d) := maskAbove (2 * d) (2 * d - t) m
      have hs_idx : s idx = false := by
        have hnot : ¬ 2 * d - t ≤ idx.val := by dsimp [idx]; omega
        simp [s, maskAbove, hnot]
      have hs_cnt : countBelow idx s = 0 := by
        dsimp [countBelow]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        rintro ⟨hji, hjt⟩
        have hnot : ¬ 2 * d - t ≤ j.val := by
          have : j.val < idx.val := hji
          dsimp [idx] at this
          omega
        simp [s, maskAbove, hnot] at hjt
      by_cases hmidx : m idx = true
      · rw [ite_eq_left hmidx, toGrassmann_mul, stdExtGen, dolbeaultToGrassmannEnd_stdVec, ih]
        change grassCreate idx (grassBasis K s) = _
        rw [grassCreate_grassBasis, ite_eq_right (by simp [hs_idx]), hs_cnt, pow_zero, one_smul]
        congr 1
        funext k
        by_cases hki : k = idx
        · subst hki
          have hle : 2 * d - (t + 1) ≤ idx.val := le_refl _
          simp [maskAbove, hle, hmidx]
        · rw [Function.update_of_ne hki]
          dsimp [s, maskAbove]
          have hiff : (2 * d - t ≤ k.val) ↔ (2 * d - (t + 1) ≤ k.val) := by
            have hk_ne : k.val ≠ 2 * d - (t + 1) := fun h => hki (Fin.ext h)
            omega
          by_cases hle : 2 * d - (t + 1) ≤ k.val
          · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]
          · rw [ite_eq_right (mt hiff.mp hle), ite_eq_right hle]
      · rw [ite_eq_right hmidx, ih]
        have hmfls : m idx = false := Bool.eq_false_iff.mpr hmidx
        congr 1
        funext k
        dsimp [maskAbove]
        by_cases hki : k = idx
        · subst hki
          have hnot : ¬ 2 * d - t ≤ idx.val := by dsimp [idx]; omega
          have hle : 2 * d - (t + 1) ≤ idx.val := le_refl _
          simp [hnot, hle, hmfls]
        · have hiff : (2 * d - t ≤ k.val) ↔ (2 * d - (t + 1) ≤ k.val) := by
            have hk_ne : k.val ≠ 2 * d - (t + 1) := fun h => hki (Fin.ext h)
            omega
          by_cases hle : 2 * d - (t + 1) ≤ k.val
          · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]
          · rw [ite_eq_right (mt hiff.mp hle), ite_eq_right hle]

lemma toGrassmann_monomialOfMask (m : BitMask (2 * d)) :
    toGrassmann K d (monomialOfMask K d m) = grassBasis K m := by
  rw [monomialOfMask, toGrassmann_monomialSuffix]
  congr 1
  funext k
  simp [maskAbove]

/-- Explicit inverse map `GrassmannSpace K (2 * d) →ₗ[K] DolbeaultCohomology K d`. -/
def fromGrassmann (K : Type*) [CommRing K] (d : ℕ) :
    GrassmannSpace K (2 * d) →ₗ[K] DolbeaultCohomology K d where
  toFun f := ∑ m : BitMask (2 * d), f m • monomialOfMask K d m
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

@[simp]
lemma fromGrassmann_apply (f : GrassmannSpace K (2 * d)) :
    fromGrassmann K d f = ∑ m : BitMask (2 * d), f m • monomialOfMask K d m := rfl

lemma toGrassmann_fromGrassmann (f : GrassmannSpace K (2 * d)) :
    toGrassmann K d (fromGrassmann K d f) = f := by
  rw [fromGrassmann_apply, map_sum]
  simp_rw [map_smul, toGrassmann_monomialOfMask]
  funext m
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single m]
  · simp [grassBasis]
  · intro s _ hsm
    have hms : m ≠ s := hsm.symm
    simp [grassBasis, hms]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma stdExtGen_mul_monomialSuffix (m : BitMask (2 * d)) :
    ∀ (t : ℕ) (ht : t ≤ 2 * d) (i : Fin (2 * d)), 2 * d - t ≤ i.val →
      stdExtGen K d i * monomialSuffix K d m t ht =
        if m i = true then 0
        else ((-1 : K) ^ countBelow i (maskAbove (2 * d) (2 * d - t) m)) •
          monomialSuffix K d (Function.update m i true) t ht
  | 0, ht, i, hi => by exfalso; have := i.isLt; omega
  | t + 1, ht, i, hi => by
      let idx : Fin (2 * d) := ⟨2 * d - (t + 1), by omega⟩
      by_cases h_eq : i = idx
      · rw [h_eq]
        dsimp [monomialSuffix]
        by_cases hmidx : m idx = true
        · rw [ite_eq_left hmidx, ← mul_assoc]
          have hsq : stdExtGen K d idx * stdExtGen K d idx = 0 :=
            ExteriorAlgebra.ι_sq_zero _
          rw [hsq, zero_mul, ite_eq_left hmidx]
        · rw [ite_eq_right hmidx, ite_eq_right hmidx]
          have hcnt : countBelow idx (maskAbove (2 * d) (2 * d - (t + 1)) m) = 0 := by
            dsimp [countBelow]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _
            rintro ⟨hji, hjt⟩
            have hnot : ¬ 2 * d - (t + 1) ≤ j.val := by
              have : j.val < idx.val := hji
              dsimp [idx] at this
              omega
            simp [maskAbove, hnot] at hjt
          rw [hcnt, pow_zero, one_smul]
          have htru : Function.update m idx true idx = true := by simp
          rw [ite_eq_left htru]
          congr 1
          exact monomialSuffix_congr (by omega) (fun k hk => by
            have hkne : k ≠ idx := by
              intro h; subst h; dsimp [idx] at hk; omega
            rw [Function.update_of_ne hkne])
      · have hgt : idx < i := by
          apply Fin.lt_def.mpr
          have hne_val : i.val ≠ idx.val := fun h => h_eq (Fin.ext h)
          dsimp [idx] at hne_val ⊢
          omega
        have hi' : 2 * d - t ≤ i.val := by
          have : idx.val < i.val := hgt
          dsimp [idx] at this
          omega
        have ih := stdExtGen_mul_monomialSuffix m t (by omega) i hi'
        dsimp [monomialSuffix]
        have hupd_idx : Function.update m i true idx = m idx :=
          Function.update_of_ne (Ne.symm h_eq) true m
        rw [hupd_idx]
        by_cases hmidx : m idx = true
        · rw [ite_eq_left hmidx]
          have hcomm : stdExtGen K d i * (stdExtGen K d idx * monomialSuffix K d m t (by omega)) =
              -(stdExtGen K d idx * (stdExtGen K d i * monomialSuffix K d m t (by omega))) := by
            dsimp only [stdExtGen]
            rw [← mul_assoc, exterior_ι_anticomm (K := K), neg_mul, mul_assoc]
          rw [hcomm, ih]
          by_cases hmi : m i = true
          · simp [hmi]
          · rw [ite_eq_right hmi, ite_eq_right hmi, ite_eq_left hmidx, mul_smul_comm]
            have hcnt : countBelow i (maskAbove (2 * d) (2 * d - (t + 1)) m) =
                countBelow i (maskAbove (2 * d) (2 * d - t) m) + 1 := by
              have h1 := countBelow_update_lt_false hgt (maskAbove (2 * d) (2 * d - (t + 1)) m)
                (by
                  have hle : 2 * d - (t + 1) ≤ idx.val := le_refl _
                  simp [maskAbove, hle, hmidx])
              have heq_mask : Function.update (maskAbove (2 * d) (2 * d - (t + 1)) m) idx false =
                  maskAbove (2 * d) (2 * d - t) m := by
                funext k
                by_cases hki : k = idx
                · subst hki
                  have hnot : ¬ 2 * d - t ≤ idx.val := by dsimp [idx]; omega
                  simp [maskAbove, hnot]
                · rw [Function.update_of_ne hki]
                  dsimp [maskAbove]
                  have hiff : (2 * d - (t + 1) ≤ k.val) ↔ (2 * d - t ≤ k.val) := by
                    have hkne : k.val ≠ 2 * d - (t + 1) := fun h => hki (Fin.ext h)
                    omega
                  by_cases hle : 2 * d - t ≤ k.val
                  · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]
                  · rw [ite_eq_right (mt hiff.mp hle), ite_eq_right hle]
              rwa [heq_mask] at h1
            rw [hcnt, pow_succ, mul_neg, mul_one, neg_smul]
        · rw [ite_eq_right hmidx, ih]
          by_cases hmi : m i = true
          · simp [hmi]
          · rw [ite_eq_right hmi, ite_eq_right hmi, ite_eq_right hmidx]
            have hmfls : m idx = false := Bool.eq_false_iff.mpr hmidx
            have heq_mask : maskAbove (2 * d) (2 * d - (t + 1)) m =
                maskAbove (2 * d) (2 * d - t) m := by
              funext k
              dsimp [maskAbove]
              by_cases hki : k = idx
              · subst hki
                have hnot : ¬ 2 * d - t ≤ idx.val := by dsimp [idx]; omega
                have hle : 2 * d - (t + 1) ≤ idx.val := le_refl _
                simp [hnot, hle, hmfls]
              · have hiff : (2 * d - (t + 1) ≤ k.val) ↔ (2 * d - t ≤ k.val) := by
                  have hkne : k.val ≠ 2 * d - (t + 1) := fun h => hki (Fin.ext h)
                  omega
                by_cases hle : 2 * d - t ≤ k.val
                · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]
                · rw [ite_eq_right (mt hiff.mp hle), ite_eq_right hle]
            rw [heq_mask]

lemma stdExtGen_mul_monomialOfMask (i : Fin (2 * d)) (m : BitMask (2 * d)) :
    stdExtGen K d i * monomialOfMask K d m =
      fromGrassmann K d (grassCreate i (grassBasis K m)) := by
  conv_lhs => rw [monomialOfMask]
  rw [stdExtGen_mul_monomialSuffix m (2 * d) (le_refl _) i (by simp),
    grassCreate_grassBasis]
  have hmask : maskAbove (2 * d) (2 * d - 2 * d) m = m := by
    funext k; simp [maskAbove]
  rw [hmask]
  by_cases hmi : m i = true
  · simp [hmi]
  · rw [ite_eq_right hmi, ite_eq_right hmi, map_smul]
    congr 1
    rw [fromGrassmann_apply, Finset.sum_eq_single (Function.update m i true)]
    · simp [grassBasis, monomialOfMask]
    · intro s _ hs
      simp [grassBasis, hs]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma fromGrassmann_grassCreate (i : Fin (2 * d)) (f : GrassmannSpace K (2 * d)) :
    fromGrassmann K d (grassCreate i f) = stdExtGen K d i * fromGrassmann K d f := by
  have hf : f = ∑ m : BitMask (2 * d), f m • grassBasis K m := by
    funext s
    rw [Finset.sum_apply, Finset.sum_eq_single s]
    · simp [grassBasis]
    · intro m _ hms; simp [grassBasis, Ne.symm hms]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hf]
  rw [map_sum, map_sum, fromGrassmann_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [LinearMap.map_smul, LinearMap.map_smul, mul_smul_comm, ← stdExtGen_mul_monomialOfMask]

lemma fromGrassmann_toGrassmann (ω : DolbeaultCohomology K d) :
    fromGrassmann K d (toGrassmann K d ω) = ω := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
      have h1 : toGrassmann K d (algebraMap K (DolbeaultCohomology K d) r) =
          r • grassBasis K (emptyMask (2 * d)) := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, toGrassmann_one]
      rw [h1, map_smul]
      have h0 : fromGrassmann K d (grassBasis K (emptyMask (2 * d))) = 1 := by
        rw [fromGrassmann_apply, Finset.sum_eq_single (emptyMask (2 * d))]
        · simp only [grassBasis, ↓reduceIte, one_smul]
          dsimp [monomialOfMask]
          have h1' : ∀ (t : ℕ) (ht : t ≤ 2 * d),
              monomialSuffix K d (emptyMask (2 * d)) t ht = 1 := by
            intro t ht
            induction t with
            | zero => rfl
            | succ t ih => simp [monomialSuffix, emptyMask, ih (by omega)]
          exact h1' (2 * d) (le_refl _)
        · intro m _ hm; simp [grassBasis, hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0, ← Algebra.algebraMap_eq_smul_one]
  | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
  | ι_mul z v hz =>
      let zE : DolbeaultCohomology K d := z
      change fromGrassmann K d (toGrassmann K d (ExteriorAlgebra.ι K v * zE)) =
        ExteriorAlgebra.ι K v * zE
      have hz' : fromGrassmann K d (toGrassmann K d zE) = zE := hz
      rw [toGrassmann_mul, dolbeaultToGrassmannEnd, ExteriorAlgebra.lift_ι_apply]
      have hgen : cotangentToGrassmannGen K d v (toGrassmann K d zE) =
          ∑ k : Fin (2 * d), cotangentCoord v k • grassCreate k (toGrassmann K d zE) := by
        change (∑ k : Fin (2 * d), cotangentCoord v k • grassCreate k) (toGrassmann K d zE) = _
        rw [LinearMap.sum_apply]
        rfl
      rw [hgen, map_sum]
      conv_rhs => rw [cotangent_eq_sum_stdVec v, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_smul, map_smul, smul_mul_assoc, fromGrassmann_grassCreate, hz']
      rfl

/-- Canonical two-sided `K`-linear isomorphism between `DolbeaultCohomology K d` and
`GrassmannSpace K (2 * d)`. -/
def dolbeaultGrassmannEquiv (K : Type*) [CommRing K] (d : ℕ) :
    DolbeaultCohomology K d ≃ₗ[K] GrassmannSpace K (2 * d) :=
  LinearEquiv.ofLinearMap (toGrassmann K d) (fromGrassmann K d)
    (LinearMap.ext toGrassmann_fromGrassmann)
    (LinearMap.ext fromGrassmann_toGrassmann)

lemma grassAnnihilate_emptyMask (k : Fin (2 * d)) :
    grassAnnihilate (K := K) k (grassBasis K (emptyMask (2 * d))) = 0 := by
  funext m
  rw [grassAnnihilate_apply]
  split_ifs with hmk
  · have hne : Function.update m k true ≠ emptyMask (2 * d) := by
      intro h; have := congrFun h k; simp [emptyMask] at this
    simp [grassBasis, hne]
  · rfl

/-- `toGrassmann` intertwines Mathlib's `CliffordAlgebra.contractLeft` on the `i`-th holomorphic
coordinate with `grassAnnihilate ⟨i.val, _⟩`. -/
theorem toGrassmann_contractLeft_hol (i : Fin d) (ω : DolbeaultCohomology K d) :
    toGrassmann K d
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (CotangentSpace K d)))
          (liftHolDual (LinearMap.proj i)) ω) =
      grassAnnihilate ⟨i.val, by omega⟩ (toGrassmann K d ω) := by
  let i' : Fin (2 * d) := ⟨i.val, by omega⟩
  change _ = grassAnnihilate i' (toGrassmann K d ω)
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r =>
      have h1 : toGrassmann K d (algebraMap K (DolbeaultCohomology K d) r) =
          r • grassBasis K (emptyMask (2 * d)) := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, toGrassmann_one]
      rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, h1, map_smul,
        grassAnnihilate_emptyMask, smul_zero]
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]
  | ι_mul z v hz =>
      let zE : DolbeaultCohomology K d := z
      have hz' :
          toGrassmann K d
            (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (CotangentSpace K d)))
              (liftHolDual (LinearMap.proj i)) zE) =
          grassAnnihilate i' (toGrassmann K d zE) := hz
      change toGrassmann K d
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (CotangentSpace K d)))
            (liftHolDual (LinearMap.proj i)) (ExteriorAlgebra.ι K v * zE)) =
        grassAnnihilate i' (toGrassmann K d (ExteriorAlgebra.ι K v * zE))
      rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, toGrassmann_mul, toGrassmann_mul,
        hz', dolbeaultToGrassmannEnd, ExteriorAlgebra.lift_ι_apply]
      have hgen : ∀ g : GrassmannSpace K (2 * d),
          cotangentToGrassmannGen K d v g =
            ∑ k : Fin (2 * d), cotangentCoord v k • grassCreate k g := by
        intro g
        change (∑ k : Fin (2 * d), cotangentCoord v k • grassCreate k) g = _
        rw [LinearMap.sum_apply]
        rfl
      rw [hgen, hgen, map_sum]
      have hanti : ∀ k : Fin (2 * d),
          grassAnnihilate i' (cotangentCoord v k • grassCreate k (toGrassmann K d zE)) =
            (if i' = k then cotangentCoord v k • toGrassmann K d zE else 0) -
              cotangentCoord v k • grassCreate k (grassAnnihilate i' (toGrassmann K d zE)) := by
        intro k
        rw [map_smul]
        have hrel := LinearMap.congr_fun
          (grassAnnihilate_grassCreate_anticomm (K := K) i' k) (toGrassmann K d zE)
        simp only [LinearMap.add_apply, Module.End.mul_apply] at hrel
        have hsub : grassAnnihilate i' (grassCreate k (toGrassmann K d zE)) =
            (if i' = k then (1 : Module.End K _) else 0) (toGrassmann K d zE) -
              grassCreate k (grassAnnihilate i' (toGrassmann K d zE)) :=
          eq_sub_of_add_eq hrel
        rw [hsub, smul_sub]
        congr 1
        split_ifs <;> simp
      simp_rw [hanti]
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i']
      · simp only [↓reduceIte, liftHolDual_apply, LinearMap.proj_apply]
        have hi_lt : i'.val < d := i.isLt
        simp [cotangentCoord, i', hi_lt]
      · intro k _ hk
        exact ite_eq_right (Ne.symm hk)
      · intro h; exact absurd (Finset.mem_univ _) h

end TwoSidedGrassmannIsomorphism

end TruthMines.QuarticCMHochschildRank
