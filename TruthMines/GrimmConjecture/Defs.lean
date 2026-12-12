import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Bertrand

set_option autoImplicit false

namespace TruthMines.GrimmConjecture

/-!
# Grimm's Conjecture: Formulations, Smooth-Kernel Hall Equivalence, and Low-Rank Theorems

Formalizes **Grimm's Conjecture** (Carl Albert Grimm, *Amer. Math. Monthly* **76**:1126–1128, 1969)
and **Weak Grimm's Conjecture** (Erdős and Selfridge, 1971):

* `IsCompositeBlock n k`: every integer in `[n, n + k - 1]` is composite (`≥ 2` and non-prime).
* `HasDistinctPrimeDivisors n k`: one can assign a prime divisor `p(x) ∣ x` to every
  `x ∈ [n, n + k - 1]` injectively (`p(x) ≠ p(y)` for `x ≠ y`).
* `smoothKernel n k`: the subset of `(k - 1)`-smooth members of `[n, n + k - 1]` (those all of
  whose prime divisors are strictly less than `k`), paired with the structurally recursive,
  kernel-computable smoothness predicate `isSmoothLtBool x k`.
-/

/-! ## Basic Definitions and Equivalences -/

/-- An integer `m : ℕ` is composite if `2 ≤ m` and `m` is not prime. -/
def IsComposite (m : ℕ) : Prop :=
  2 ≤ m ∧ ¬ m.Prime

instance instDecidablePredIsComposite : DecidablePred IsComposite :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `[n, n + k - 1]` is a block of `k` consecutive composite integers. -/
def IsCompositeBlock (n k : ℕ) : Prop :=
  ∀ x ∈ Finset.Ico n (n + k), IsComposite x

instance instDecidableIsCompositeBlock (n k : ℕ) : Decidable (IsCompositeBlock n k) :=
  inferInstanceAs (Decidable (∀ x ∈ Finset.Ico n (n + k), IsComposite x))

/-- `[n, n + k - 1]` admits pairwise distinct prime divisors, one dividing each member. -/
def HasDistinctPrimeDivisors (n k : ℕ) : Prop :=
  ∃ f : { x // x ∈ Finset.Ico n (n + k) } → ℕ,
    (∀ x, (f x).Prime ∧ f x ∣ x.1) ∧ Function.Injective f

/-- Equivalence between `HasDistinctPrimeDivisors n k` and Grimm's `Fin k`-indexed formulation
`p : Fin k → ℕ` with `(p i).Prime`, `p i ∣ (n + i)`, and `Injective p`. -/
theorem hasDistinctPrimeDivisors_iff_fin (n k : ℕ) :
    HasDistinctPrimeDivisors n k ↔
      ∃ p : Fin k → ℕ, (∀ i : Fin k, (p i).Prime ∧ p i ∣ (n + i.1)) ∧ Function.Injective p := by
  let e : Fin k ≃ { x // x ∈ Finset.Ico n (n + k) } :=
    { toFun := fun i => ⟨n + i.1, Finset.mem_Ico.mpr ⟨Nat.le_add_right n i.1,
        Nat.add_lt_add_left i.2 n⟩⟩
      invFun := fun x => ⟨x.1 - n, by
        have hx := Finset.mem_Ico.mp x.2
        omega⟩
      left_inv := fun i => by
        ext
        dsimp
        omega
      right_inv := fun x => by
        ext
        dsimp
        have hx := Finset.mem_Ico.mp x.2
        omega }
  constructor
  · rintro ⟨f, hf, hinj⟩
    refine ⟨f ∘ e, fun i => hf (e i), hinj.comp e.injective⟩
  · rintro ⟨p, hp, hinj⟩
    refine ⟨p ∘ e.symm, ?_, hinj.comp e.symm.injective⟩
    intro x
    have h := hp (e.symm x)
    have hval : n + (e.symm x).1 = x.1 := by
      have hx := Finset.mem_Ico.mp x.2
      dsimp [e]
      omega
    rwa [hval] at h

/-- **Grimm's Conjecture (1969)**: every block of `k` consecutive composite integers admits
pairwise distinct prime divisors. -/
def GrimmPrimeDivisorConjecture : Prop :=
  ∀ n k : ℕ, IsCompositeBlock n k → HasDistinctPrimeDivisors n k

/-- Weak Grimm prime-divisor count on `[n, n + k - 1]`: the union of prime divisors of members of
`[n, n + k - 1]` has cardinality at least `k`. -/
def HasWeakGrimmCount (n k : ℕ) : Prop :=
  k ≤ ((Finset.Ico n (n + k)).biUnion Nat.primeFactors).card

/-- **Weak Grimm's Conjecture (Grimm 1969; Erdős–Selfridge 1971)**: the product of `k` consecutive
composite integers has at least `k` distinct prime divisors. -/
def WeakGrimmPrimeDivisorConjecture : Prop :=
  ∀ n k : ℕ, IsCompositeBlock n k → HasWeakGrimmCount n k

/-- `HasDistinctPrimeDivisors n k` implies `HasWeakGrimmCount n k` whenever `1 ≤ n`. -/
theorem hasWeakGrimmCount_of_hasDistinctPrimeDivisors {n k : ℕ} (hn : 1 ≤ n)
    (h : HasDistinctPrimeDivisors n k) : HasWeakGrimmCount n k := by
  rw [hasDistinctPrimeDivisors_iff_fin] at h
  rcases h with ⟨p, hp, hinj⟩
  unfold HasWeakGrimmCount
  have hsub : Finset.univ.image p ⊆ (Finset.Ico n (n + k)).biUnion Nat.primeFactors := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨n + i.1, Finset.mem_Ico.mpr ⟨Nat.le_add_right n i.1, Nat.add_lt_add_left i.2 n⟩, ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨(hp i).1, (hp i).2, by omega⟩
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image p).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.Ico n (n + k)).biUnion Nat.primeFactors).card := Finset.card_le_card hsub

/-- Grimm's Conjecture implies Weak Grimm's Conjecture. -/
theorem grimmPrimeDivisorConjecture_implies_weak (h : GrimmPrimeDivisorConjecture) :
    WeakGrimmPrimeDivisorConjecture := by
  intro n k hcomp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [HasWeakGrimmCount]
  · have hn_mem : n ∈ Finset.Ico n (n + k) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hn2 : 2 ≤ n := (hcomp n hn_mem).1
    exact hasWeakGrimmCount_of_hasDistinctPrimeDivisors (by omega) (h n k hcomp)

/-! ## Structurally Recursive Smoothness Engine and the `(k - 1)`-Smooth Kernel -/

/-- Repeatedly divide `x` by `d` up to `fuel` times (structurally recursive on `fuel`). -/
def stripFactor (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % d = 0 then stripFactor d fuel (x / d) else x

/-- Strip all factors `2, 3, ..., k - 1` from `x` (structurally recursive on `k`). -/
def stripBelow (fuel : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | 1, x => x
  | j + 2, x => stripFactor (j + 2) fuel (stripBelow fuel (j + 1) x)

/-- Structurally recursive Boolean test for whether `x ≥ 1` is `(k - 1)`-smooth. -/
def isSmoothLtBool (x k : ℕ) : Bool :=
  decide (0 < x ∧ stripBelow x (k - 1) x = 1)

theorem stripFactor_pos_and_dvd {d : ℕ} (hd : 2 ≤ d) :
    ∀ (fuel x : ℕ), 0 < x → 0 < stripFactor d fuel x ∧ stripFactor d fuel x ∣ x
  | 0, x, hx => ⟨hx, dvd_refl x⟩
  | fuel + 1, x, hx => by
      unfold stripFactor
      split_ifs with hmod
      · have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hmod
        have hle : d ≤ x := Nat.le_of_dvd hx hdvd
        have hqpos : 0 < x / d := Nat.div_pos hle (by omega)
        obtain ⟨hp, hdv⟩ := stripFactor_pos_and_dvd hd fuel (x / d) hqpos
        exact ⟨hp, dvd_trans hdv (Nat.div_dvd_of_dvd hdvd)⟩
      · exact ⟨hx, dvd_refl x⟩

theorem stripFactor_prime_dvd {d : ℕ} :
    ∀ (fuel x : ℕ) {p : ℕ}, p.Prime → p ∣ x → p ∣ d ∨ p ∣ stripFactor d fuel x
  | 0, _, _, _, hpx => Or.inr hpx
  | fuel + 1, x, p, hp, hpx => by
      unfold stripFactor
      split_ifs with hmod
      · have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hmod
        have heq : d * (x / d) = x := Nat.mul_div_cancel' hdvd
        rw [← heq] at hpx
        rcases hp.dvd_mul.mp hpx with hpd | hpq
        · exact Or.inl hpd
        · exact stripFactor_prime_dvd fuel (x / d) hp hpq
      · exact Or.inr hpx

theorem stripFactor_not_dvd {d : ℕ} (hd : 2 ≤ d) :
    ∀ (fuel x : ℕ), 0 < x → x ≤ fuel → ¬ (d ∣ stripFactor d fuel x)
  | 0, x, hx, hle => by omega
  | fuel + 1, x, hx, hle => by
      unfold stripFactor
      split_ifs with hmod
      · have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hmod
        have hdle : d ≤ x := Nat.le_of_dvd hx hdvd
        have hqpos : 0 < x / d := Nat.div_pos hdle (by omega)
        have hqlt : x / d < x := Nat.div_lt_self hx (by omega)
        exact stripFactor_not_dvd hd fuel (x / d) hqpos (by omega)
      · intro hdvd
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

theorem stripBelow_spec {fuel x : ℕ} (hx : 0 < x) (hxf : x ≤ fuel) :
    ∀ m : ℕ,
      0 < stripBelow fuel m x ∧
      stripBelow fuel m x ∣ x ∧
      (∀ p : ℕ, p.Prime → p ∣ x → p ≤ m ∨ p ∣ stripBelow fuel m x) ∧
      (∀ d : ℕ, 2 ≤ d → d ≤ m → ¬ (d ∣ stripBelow fuel m x))
  | 0 => ⟨hx, dvd_refl x, fun _ _ hpx => Or.inr hpx, fun d hd2 hd0 => by omega⟩
  | 1 => ⟨hx, dvd_refl x, fun _ _ hpx => Or.inr hpx, fun d hd2 hd1 => by omega⟩
  | j + 2 => by
      obtain ⟨hpos1, hdvd1, hpr1, hnd1⟩ := stripBelow_spec hx hxf (j + 1)
      set r := stripBelow fuel (j + 1) x
      have hrle : r ≤ fuel := le_trans (Nat.le_of_dvd hx hdvd1) hxf
      obtain ⟨hpos2, hdvd2⟩ := stripFactor_pos_and_dvd (d := j + 2) (by omega) fuel r hpos1
      refine ⟨hpos2, dvd_trans hdvd2 hdvd1, ?_, ?_⟩
      · intro p hp hpx
        rcases hpr1 p hp hpx with hle | hpr
        · exact Or.inl (by omega)
        · rcases stripFactor_prime_dvd (d := j + 2) fuel r hp hpr with hpd | hps
          · exact Or.inl (Nat.le_of_dvd (by omega) hpd)
          · exact Or.inr hps
      · intro d hd2 hdm hdd
        by_cases hdj : d ≤ j + 1
        · exact hnd1 d hd2 hdj (dvd_trans hdd hdvd2)
        · have heq : d = j + 2 := by omega
          rw [heq] at hdd
          exact stripFactor_not_dvd (d := j + 2) (by omega) fuel r hpos1 hrle hdd

theorem isSmoothLtBool_eq_true_iff {x k : ℕ} (hx : 0 < x) :
    isSmoothLtBool x k = true ↔ ∀ p ∈ x.primeFactors, p < k := by
  unfold isSmoothLtBool
  rw [decide_eq_true_iff]
  obtain ⟨hpos, hdvd, hpr, hnd⟩ := stripBelow_spec hx (le_refl x) (k - 1)
  constructor
  · rintro ⟨_, hr1⟩ p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    rcases hpr p hp_prime hp_dvd with hle | hdiv1
    · have hp2 := hp_prime.two_le
      omega
    · rw [hr1] at hdiv1
      exact False.elim (hp_prime.not_dvd_one hdiv1)
  · intro hsm
    refine ⟨hx, ?_⟩
    by_contra hr_ne
    set q := (stripBelow x (k - 1) x).minFac
    have hqp : q.Prime := Nat.minFac_prime hr_ne
    have hqd_r : q ∣ stripBelow x (k - 1) x := Nat.minFac_dvd _
    have hqd_x : q ∣ x := dvd_trans hqd_r hdvd
    have hq_mem : q ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd_x, by omega⟩
    have hq_lt : q < k := hsm q hq_mem
    have hq2 : 2 ≤ q := hqp.two_le
    exact hnd q hq2 (by omega) hqd_r

/-- The critical `(k - 1)`-smooth kernel of `[n, n + k - 1]`: those members `x ∈ [n, n + k - 1]`
whose prime divisors are all strictly less than `k`. -/
def smoothKernel (n k : ℕ) : Finset ℕ :=
  (Finset.Ico n (n + k)).filter (fun x => ∀ p ∈ x.primeFactors, p < k)

/-- Kernel-computable avatar of `smoothKernel n k` via `isSmoothLtBool`. -/
def computableSmoothKernel (n k : ℕ) : Finset ℕ :=
  (Finset.Ico n (n + k)).filter (fun x => isSmoothLtBool x k = true)

@[simp]
theorem mem_smoothKernel {n k x : ℕ} :
    x ∈ smoothKernel n k ↔ x ∈ Finset.Ico n (n + k) ∧ ∀ p ∈ x.primeFactors, p < k :=
  Finset.mem_filter

theorem smoothKernel_eq_computable {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    smoothKernel n k = computableSmoothKernel n k := by
  ext x
  simp only [smoothKernel, computableSmoothKernel, Finset.mem_filter]
  refine and_congr_right fun hx => ?_
  have hx_pos : 0 < x := by
    have := Finset.mem_Ico.mp hx
    omega
  exact (isSmoothLtBool_eq_true_iff hx_pos).symm

/-- Any integer `d ≥ k` divides at most one member of `[n, n + k - 1]`. -/
theorem eq_of_ge_dvd_mem_Ico {n k d x y : ℕ} (hd : k ≤ d)
    (hx : x ∈ Finset.Ico n (n + k)) (hy : y ∈ Finset.Ico n (n + k))
    (hdx : d ∣ x) (hdy : d ∣ y) : x = y := by
  rw [Finset.mem_Ico] at hx hy
  rcases le_total x y with hxy | hyx
  · have hdvd : d ∣ (y - x) := Nat.dvd_sub hdy hdx
    by_contra hne
    have hpos : 0 < y - x := by omega
    have hle : d ≤ y - x := Nat.le_of_dvd hpos hdvd
    omega
  · have hdvd : d ∣ (x - y) := Nat.dvd_sub hdx hdy
    by_contra hne
    have hpos : 0 < x - y := by omega
    have hle : d ≤ x - y := Nat.le_of_dvd hpos hdvd
    omega

/-- Every member of `[n, n + k - 1] \ smoothKernel n k` has a prime divisor `p ≥ k`. -/
theorem exists_prime_ge_dvd_of_not_mem_smoothKernel {n k x : ℕ}
    (hx : x ∈ Finset.Ico n (n + k)) (hns : x ∉ smoothKernel n k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ k ≤ p := by
  rw [mem_smoothKernel] at hns
  push Not at hns
  rcases hns hx with ⟨p, hp, hkp⟩
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hkp⟩

/-- **Non-Weakening Smooth-Kernel Hall Equivalence**:
For every `n ≥ 2` and `k : ℕ`, the entire block `[n, n + k - 1]` admits pairwise distinct prime
divisors if and only if its `(k - 1)`-smooth subset `smoothKernel n k` satisfies Hall's Marriage
Condition (`∀ T ⊆ smoothKernel n k, T.card ≤ (T.biUnion Nat.primeFactors).card`). -/
theorem hasDistinctPrimeDivisors_iff_smoothKernel_hall {n k : ℕ} (hn : 2 ≤ n) :
    HasDistinctPrimeDivisors n k ↔
      ∀ T ⊆ smoothKernel n k, T.card ≤ (T.biUnion Nat.primeFactors).card := by
  constructor
  · rintro ⟨f, hf, hinj⟩ T hT
    have hTB : ∀ x ∈ T, x ∈ Finset.Ico n (n + k) :=
      fun x hx => (mem_smoothKernel.mp (hT hx)).1
    let g : { x // x ∈ T } → ℕ := fun x => f ⟨x.1, hTB x.1 x.2⟩
    have hginj : Function.Injective g := by
      intro x y hxy
      have heq : (⟨x.1, hTB x.1 x.2⟩ : { z // z ∈ Finset.Ico n (n + k) }) = ⟨y.1, hTB y.1 y.2⟩ :=
        hinj hxy
      exact Subtype.ext (Subtype.mk.inj heq)
    have hsub : Finset.univ.image g ⊆ T.biUnion Nat.primeFactors := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      rw [Finset.mem_biUnion]
      have hx_ico := Finset.mem_Ico.mp (hTB x.1 x.2)
      refine ⟨x.1, x.2, Nat.mem_primeFactors.mpr ?_⟩
      exact ⟨(hf ⟨x.1, hTB x.1 x.2⟩).1, (hf ⟨x.1, hTB x.1 x.2⟩).2, by omega⟩
    calc
      T.card = (Finset.univ : Finset { x // x ∈ T }).card := by simp
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ (T.biUnion Nat.primeFactors).card := Finset.card_le_card hsub
  · intro hHall
    have hHallSub : ∀ s : Finset { x // x ∈ smoothKernel n k },
        s.card ≤ (s.biUnion (fun x => x.1.primeFactors)).card := by
      intro s
      let T : Finset ℕ := s.image Subtype.val
      have hTS : T ⊆ smoothKernel n k := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
        exact x.2
      have hcardT : T.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have hbi : T.biUnion Nat.primeFactors = s.biUnion (fun x => x.1.primeFactors) := by
        ext p
        simp [T, Finset.mem_biUnion]
      rw [← hcardT, ← hbi]
      exact hHall T hTS
    rcases (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun x : { x // x ∈ smoothKernel n k } => x.1.primeFactors)).mp hHallSub with ⟨fs, hfs_inj, hfs_mem⟩
    classical
    let f : { x // x ∈ Finset.Ico n (n + k) } → ℕ := fun x =>
      if hxs : x.1 ∈ smoothKernel n k then
        fs ⟨x.1, hxs⟩
      else
        Classical.choose (exists_prime_ge_dvd_of_not_mem_smoothKernel x.2 hxs)
    refine ⟨f, ?_, ?_⟩
    · intro x
      dsimp [f]
      split_ifs with hxs
      · have hm := hfs_mem ⟨x.1, hxs⟩
        exact ⟨Nat.prime_of_mem_primeFactors hm, Nat.dvd_of_mem_primeFactors hm⟩
      · have hc := Classical.choose_spec (exists_prime_ge_dvd_of_not_mem_smoothKernel x.2 hxs)
        exact ⟨hc.1, hc.2.1⟩
    · intro x y hxy
      dsimp [f] at hxy
      by_cases hxs : x.1 ∈ smoothKernel n k <;> by_cases hys : y.1 ∈ smoothKernel n k
      · simp only [hxs, hys, ↓reduceDIte] at hxy
        have heq := hfs_inj hxy
        exact Subtype.ext (Subtype.mk.inj heq)
      · simp only [hxs, hys, ↓reduceDIte] at hxy
        have hlt : fs ⟨x.1, hxs⟩ < k :=
          (mem_smoothKernel.mp hxs).2 _ (hfs_mem ⟨x.1, hxs⟩)
        have hge : k ≤ Classical.choose (exists_prime_ge_dvd_of_not_mem_smoothKernel y.2 hys) :=
          (Classical.choose_spec (exists_prime_ge_dvd_of_not_mem_smoothKernel y.2 hys)).2.2
        omega
      · simp only [hxs, hys, ↓reduceDIte] at hxy
        have hge : k ≤ Classical.choose (exists_prime_ge_dvd_of_not_mem_smoothKernel x.2 hxs) :=
          (Classical.choose_spec (exists_prime_ge_dvd_of_not_mem_smoothKernel x.2 hxs)).2.2
        have hlt : fs ⟨y.1, hys⟩ < k :=
          (mem_smoothKernel.mp hys).2 _ (hfs_mem ⟨y.1, hys⟩)
        omega
      · simp only [hxs, hys, ↓reduceDIte] at hxy
        set p := Classical.choose (exists_prime_ge_dvd_of_not_mem_smoothKernel x.2 hxs)
        have hcx := Classical.choose_spec (exists_prime_ge_dvd_of_not_mem_smoothKernel x.2 hxs)
        have hcy := Classical.choose_spec (exists_prime_ge_dvd_of_not_mem_smoothKernel y.2 hys)
        have hpy : p ∣ y.1 := hxy ▸ hcy.2.1
        exact Subtype.ext (eq_of_ge_dvd_mem_Ico hcx.2.2 x.2 y.2 hcx.2.1 hpy)

/-! ## Bertrand Composite-Run Lower Bound and Anti-Divisibility -/

/-- **Bertrand Composite-Run Lower Bound**:
Every nonempty block `[n, n + k - 1]` of `k ≥ 1` consecutive composite integers satisfies
`k + 2 ≤ n`. -/
theorem add_two_le_start_of_isCompositeBlock {n k : ℕ} (hk : 1 ≤ k)
    (hcomp : IsCompositeBlock n k) : k + 2 ≤ n := by
  have hn_mem : n ∈ Finset.Ico n (n + k) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hn2 : 2 ≤ n := (hcomp n hn_mem).1
  by_contra hlt
  have hm0 : n - 1 ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul (n - 1) hm0 with ⟨p, hp, hgt, hle⟩
  have hp_mem : p ∈ Finset.Ico n (n + k) := by
    rw [Finset.mem_Ico]
    omega
  exact (hcomp p hp_mem).2 hp

/-- When `k ≤ n`, no member of `[n, n + k - 1]` divides a strictly larger member of `[n, n + k - 1]`. -/
theorem not_dvd_of_lt_mem_Ico {n k x y : ℕ} (hkn : k ≤ n)
    (hx : x ∈ Finset.Ico n (n + k)) (hy : y ∈ Finset.Ico n (n + k)) (hxy : x < y) :
    ¬ x ∣ y := by
  rw [Finset.mem_Ico] at hx hy
  rintro ⟨c, rfl⟩
  have hc2 : 2 ≤ c := by
    rcases c with _ | _ | c'
    · omega
    · omega
    · omega
  have hmul : 2 * x ≤ x * c := by nlinarith
  omega

/-- No member of a composite block divides a strictly larger member of the same composite block. -/
theorem not_dvd_of_lt_mem_compositeBlock {n k x y : ℕ} (hcomp : IsCompositeBlock n k)
    (hx : x ∈ Finset.Ico n (n + k)) (hy : y ∈ Finset.Ico n (n + k)) (hxy : x < y) :
    ¬ x ∣ y := by
  have hk : 1 ≤ k := by
    rw [Finset.mem_Ico] at hx hy
    omega
  have hkn : k ≤ n := by
    have h := add_two_le_start_of_isCompositeBlock hk hcomp
    omega
  exact not_dvd_of_lt_mem_Ico hkn hx hy hxy

/-! ## Even Smooth Multiples When `n ≤ k - 1` -/

/-- Every even integer `x ∈ [n, n + k - 1]` with `2 ≤ x ≤ 2 * (k - 1)` and `3 ≤ k` belongs to
`smoothKernel n k`. -/
theorem even_mem_smoothKernel_of_le_two_mul {n k x : ℕ} (hk : 3 ≤ k)
    (hx_ico : x ∈ Finset.Ico n (n + k)) (hx2 : 2 ≤ x) (hle : x ≤ 2 * (k - 1))
    (heven : Even x) : x ∈ smoothKernel n k := by
  rw [mem_smoothKernel]
  refine ⟨hx_ico, ?_⟩
  rcases heven with ⟨m, rfl⟩
  have hm_eq : m + m = 2 * m := by ring
  rw [hm_eq] at hx2 hle ⊢
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ 2 * m := Nat.dvd_of_mem_primeFactors hp
  rcases hp_prime.dvd_mul.mp hp_dvd with hp2 | hpm
  · have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  · have hm_pos : 0 < m := by omega
    have hlem : p ≤ m := Nat.le_of_dvd hm_pos hpm
    omega

/-- Whenever `3 ≤ k`, `2 ≤ n`, and `n ≤ k - 1`, `[n, n + k - 1]` contains at least `k / 2`
even `(k - 1)`-smooth integers, so `k / 2 ≤ (smoothKernel n k).card`. -/
theorem half_le_card_smoothKernel_of_le_sub_one {n k : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (hnk : n ≤ k - 1) : k / 2 ≤ (smoothKernel n k).card := by
  let g : ℕ → ℕ := fun j => 2 * ((n + 1) / 2 + j)
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    omega
  have hsub : (Finset.range (k / 2)).image g ⊆ smoothKernel n k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    dsimp [g]
    refine even_mem_smoothKernel_of_le_two_mul hk ?_ (by omega) (by omega)
      ⟨(n + 1) / 2 + j, by ring⟩
    rw [Finset.mem_Ico]
    omega
  calc
    k / 2 = (Finset.range (k / 2)).card := by simp
    _ = ((Finset.range (k / 2)).image g).card := (Finset.card_image_of_injective _ hginj).symm
    _ ≤ (smoothKernel n k).card := Finset.card_le_card hsub

/-! ## Sharp Resolutions for `(smoothKernel n k).card ≤ 1` and `≤ 2`, and Lengths `k ≤ 3` -/

/-- Every integer `x ≥ 2` has at least one prime divisor (`1 ≤ x.primeFactors.card`). -/
theorem one_le_card_primeFactors {x : ℕ} (hx : 2 ≤ x) : 1 ≤ x.primeFactors.card := by
  have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : x.minFac ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmp, Nat.minFac_dvd x, by omega⟩
  exact Finset.card_pos.mpr ⟨x.minFac, hmem⟩

/-- If `2 ≤ x`, `2 ≤ y`, and `x.primeFactors ∪ y.primeFactors ⊆ {p}`, then either `x ∣ y` or `y ∣ x`. -/
theorem dvd_or_dvd_of_primeFactors_subset_singleton {x y p : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hpx : x.primeFactors ⊆ {p}) (hpy : y.primeFactors ⊆ {p}) :
    x ∣ y ∨ y ∣ x := by
  set g := Nat.gcd x y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y (by omega)
  by_cases hxg : x / g = 1
  · left
    rcases Nat.gcd_dvd_left x y with ⟨c, hcx⟩
    have hc1 : c = 1 := by
      have hdiv : (g * c) / g = c := Nat.mul_div_right c hg_pos
      rw [← hcx, hxg] at hdiv
      exact hdiv.symm
    have hx_eq : x = g := by rw [hcx, hc1, mul_one]
    rw [hx_eq]
    exact Nat.gcd_dvd_right x y
  · by_cases hyg : y / g = 1
    · right
      rcases Nat.gcd_dvd_right x y with ⟨c, hcy⟩
      have hc1 : c = 1 := by
        have hdiv : (g * c) / g = c := Nat.mul_div_right c hg_pos
        rw [← hcy, hyg] at hdiv
        exact hdiv.symm
      have hy_eq : y = g := by rw [hcy, hc1, mul_one]
      rw [hy_eq]
      exact Nat.gcd_dvd_left x y
    · exfalso
      have hcop : Nat.Coprime (x / g) (y / g) :=
        Nat.coprime_div_gcd_div_gcd hg_pos
      set qx := (x / g).minFac
      set qy := (y / g).minFac
      have hqx_p : qx.Prime := Nat.minFac_prime hxg
      have hqy_p : qy.Prime := Nat.minFac_prime hyg
      have hqx_dvd_x : qx ∣ x :=
        dvd_trans (Nat.minFac_dvd (x / g)) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y))
      have hqy_dvd_y : qy ∣ y :=
        dvd_trans (Nat.minFac_dvd (y / g)) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x y))
      have hqx_eq : qx = p :=
        Finset.mem_singleton.mp (hpx (Nat.mem_primeFactors.mpr ⟨hqx_p, hqx_dvd_x, by omega⟩))
      have hqy_eq : qy = p :=
        Finset.mem_singleton.mp (hpy (Nat.mem_primeFactors.mpr ⟨hqy_p, hqy_dvd_y, by omega⟩))
      have hp_dvd_xg : p ∣ (x / g) := hqx_eq ▸ Nat.minFac_dvd (x / g)
      have hp_dvd_yg : p ∣ (y / g) := hqy_eq ▸ Nat.minFac_dvd (y / g)
      have hp_dvd_one : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_xg hp_dvd_yg
      exact (hqx_eq ▸ hqx_p).not_dvd_one hp_dvd_one

/-- When `k ≤ n`, no `2`-element subset `T ⊆ [n, n + k - 1]` (`n ≥ 2`) can have
`(T.biUnion Nat.primeFactors).card ≤ 1`. -/
theorem two_le_card_biUnion_primeFactors_of_card_eq_two {n k : ℕ} (hn : 2 ≤ n) (hkn : k ≤ n)
    {T : Finset ℕ} (hT : T ⊆ Finset.Ico n (n + k)) (hcard : T.card = 2) :
    2 ≤ (T.biUnion Nat.primeFactors).card := by
  rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
  have hx_ico : x ∈ Finset.Ico n (n + k) := hT (by simp)
  have hy_ico : y ∈ Finset.Ico n (n + k) := hT (by simp)
  have hx2 : 2 ≤ x := by have := Finset.mem_Ico.mp hx_ico; omega
  have hy2 : 2 ≤ y := by have := Finset.mem_Ico.mp hy_ico; omega
  by_contra hlt
  have hpos : 1 ≤ (({x, y} : Finset ℕ).biUnion Nat.primeFactors).card := by
    calc
      1 ≤ x.primeFactors.card := one_le_card_primeFactors hx2
      _ ≤ (({x, y} : Finset ℕ).biUnion Nat.primeFactors).card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem Nat.primeFactors (by simp))
  have hc1 : (({x, y} : Finset ℕ).biUnion Nat.primeFactors).card = 1 := by omega
  rcases Finset.card_eq_one.mp hc1 with ⟨p, hp_eq⟩
  have hpx : x.primeFactors ⊆ {p} := by
    rw [← hp_eq]
    exact Finset.subset_biUnion_of_mem Nat.primeFactors (by simp)
  have hpy : y.primeFactors ⊆ {p} := by
    rw [← hp_eq]
    exact Finset.subset_biUnion_of_mem Nat.primeFactors (by simp)
  rcases lt_or_gt_of_ne hxy with hlt_xy | hgt_xy
  · rcases dvd_or_dvd_of_primeFactors_subset_singleton hx2 hy2 hpx hpy with hdiv | hdiv
    · exact not_dvd_of_lt_mem_Ico hkn hx_ico hy_ico hlt_xy hdiv
    · have hle : y ≤ x := Nat.le_of_dvd (by omega) hdiv
      omega
  · rcases dvd_or_dvd_of_primeFactors_subset_singleton hx2 hy2 hpx hpy with hdiv | hdiv
    · have hle : x ≤ y := Nat.le_of_dvd (by omega) hdiv
      omega
    · exact not_dvd_of_lt_mem_Ico hkn hy_ico hx_ico hgt_xy hdiv

/-- **Unconditional Single-Smooth Theorem**:
For every `n ≥ 2` and `k : ℕ`, if `[n, n + k - 1]` contains at most one `(k - 1)`-smooth member,
then `HasDistinctPrimeDivisors n k` holds. -/
theorem hasDistinctPrimeDivisors_of_smoothKernel_card_le_one {n k : ℕ} (hn : 2 ≤ n)
    (hcard : (smoothKernel n k).card ≤ 1) : HasDistinctPrimeDivisors n k := by
  rw [hasDistinctPrimeDivisors_iff_smoothKernel_hall hn]
  intro T hT
  have hTc : T.card ≤ 1 := le_trans (Finset.card_le_card hT) hcard
  interval_cases h : T.card
  · omega
  · rcases Finset.card_eq_one.mp h with ⟨x, rfl⟩
    have hx_ico := (mem_smoothKernel.mp (hT (Finset.mem_singleton_self x))).1
    have hx2 : 2 ≤ x := by have := Finset.mem_Ico.mp hx_ico; omega
    simpa using one_le_card_primeFactors hx2

/-- Whenever `2 ≤ n` and `k ≤ n`, at most two `(k - 1)`-smooth members suffice for
`HasDistinctPrimeDivisors n k`. -/
theorem hasDistinctPrimeDivisors_of_smoothKernel_card_le_two_of_le {n k : ℕ}
    (hn : 2 ≤ n) (hkn : k ≤ n) (hcard : (smoothKernel n k).card ≤ 2) :
    HasDistinctPrimeDivisors n k := by
  rw [hasDistinctPrimeDivisors_iff_smoothKernel_hall hn]
  intro T hT
  have hTc : T.card ≤ 2 := le_trans (Finset.card_le_card hT) hcard
  have hTB : T ⊆ Finset.Ico n (n + k) := fun x hx => (mem_smoothKernel.mp (hT hx)).1
  interval_cases h : T.card
  · omega
  · rcases Finset.card_eq_one.mp h with ⟨x, rfl⟩
    have hx_ico := hTB (Finset.mem_singleton_self x)
    have hx2 : 2 ≤ x := by have := Finset.mem_Ico.mp hx_ico; omega
    simpa using one_le_card_primeFactors hx2
  · exact two_le_card_biUnion_primeFactors_of_card_eq_two hn hkn hTB h

/-- **Sharp Double-Smooth Theorem (`k ≥ 4`)**:
For every `n ≥ 2` and `k ≥ 4`, if `(smoothKernel n k).card ≤ 2`, then
`HasDistinctPrimeDivisors n k` holds. -/
theorem hasDistinctPrimeDivisors_of_smoothKernel_card_le_two {n k : ℕ}
    (hn : 2 ≤ n) (hk : 4 ≤ k) (hcard : (smoothKernel n k).card ≤ 2) :
    HasDistinctPrimeDivisors n k := by
  by_cases hkn : k ≤ n
  · exact hasDistinctPrimeDivisors_of_smoothKernel_card_le_two_of_le hn hkn hcard
  · by_cases hk6 : 6 ≤ k
    · have hhalf : k / 2 ≤ (smoothKernel n k).card :=
        half_le_card_smoothKernel_of_le_sub_one (by omega) hn (by omega)
      omega
    · exfalso
      rw [smoothKernel_eq_computable (by omega) k] at hcard
      interval_cases k <;> interval_cases n <;> exact absurd hcard (by decide)

/-- Sharpness of `k ≥ 4` in `hasDistinctPrimeDivisors_of_smoothKernel_card_le_two`:
at `n = 2, k = 3` (`[2, 3, 4]`), `(smoothKernel 2 3).card = 2` (`{2, 4}`), yet
`¬ HasDistinctPrimeDivisors 2 3`. -/
theorem smoothKernel_two_three_card_and_failure :
    (smoothKernel 2 3).card = 2 ∧ ¬ HasDistinctPrimeDivisors 2 3 := by
  have hker : smoothKernel 2 3 = {2, 4} := by
    rw [smoothKernel_eq_computable (by decide) 3]
    decide
  refine ⟨by rw [hker]; decide, ?_⟩
  rw [hasDistinctPrimeDivisors_iff_smoothKernel_hall (by decide)]
  intro h
  have hsub := h {2, 4} (by rw [hker])
  have hbi : (({2, 4} : Finset ℕ).biUnion Nat.primeFactors) ⊆ {2} := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨x, hx, hpx⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hpx
    have hp_dvd := Nat.dvd_of_mem_primeFactors hpx
    have hp_le : p ≤ 2 := by
      rcases Finset.mem_insert.mp hx with rfl | hx4
      · exact Nat.le_of_dvd (by decide) hp_dvd
      · rw [Finset.mem_singleton.mp hx4] at hp_dvd
        have h4 : 4 = 2 * 2 := rfl
        rw [h4] at hp_dvd
        rcases hp_prime.dvd_mul.mp hp_dvd with h2 | h2 <;> exact Nat.le_of_dvd (by decide) h2
    have hp_ge := hp_prime.two_le
    rw [Finset.mem_singleton]
    omega
  have hc1 : (({2, 4} : Finset ℕ).biUnion Nat.primeFactors).card ≤ ({2} : Finset ℕ).card :=
    Finset.card_le_card hbi
  have hc2 : ({2, 4} : Finset ℕ).card = 2 := by decide
  have hc3 : ({2} : Finset ℕ).card = 1 := by decide
  omega

/-- **All-Length Composite Double-Smooth Theorem**:
Every composite block `[n, n + k - 1]` of every length `k` with `(smoothKernel n k).card ≤ 2`
satisfies `HasDistinctPrimeDivisors n k`. -/
theorem grimm_of_smoothKernel_card_le_two {n k : ℕ} (hcomp : IsCompositeBlock n k)
    (hcard : (smoothKernel n k).card ≤ 2) : HasDistinctPrimeDivisors n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hasDistinctPrimeDivisors_iff_fin]
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hkn := add_two_le_start_of_isCompositeBlock hk hcomp
    exact hasDistinctPrimeDivisors_of_smoothKernel_card_le_two_of_le (by omega) (by omega) hcard

/-- Every empty block (`k = 0`) satisfies `HasDistinctPrimeDivisors n 0`. -/
theorem hasDistinctPrimeDivisors_length_zero (n : ℕ) : HasDistinctPrimeDivisors n 0 := by
  rw [hasDistinctPrimeDivisors_iff_fin]
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Every singleton block `[n]` (`n ≥ 2`) satisfies `HasDistinctPrimeDivisors n 1`. -/
theorem hasDistinctPrimeDivisors_length_one {n : ℕ} (hn : 2 ≤ n) :
    HasDistinctPrimeDivisors n 1 := by
  apply hasDistinctPrimeDivisors_of_smoothKernel_card_le_one hn
  calc
    (smoothKernel n 1).card ≤ (Finset.Ico n (n + 1)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = 1 := by simp

/-- Every consecutive pair `[n, n + 1]` (`n ≥ 2`) satisfies `HasDistinctPrimeDivisors n 2`
(regardless of compositeness). -/
theorem hasDistinctPrimeDivisors_length_two {n : ℕ} (hn : 2 ≤ n) :
    HasDistinctPrimeDivisors n 2 := by
  apply hasDistinctPrimeDivisors_of_smoothKernel_card_le_two_of_le hn hn
  calc
    (smoothKernel n 2).card ≤ (Finset.Ico n (n + 2)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 := by simp

/-- Every triple `[n, n + 1, n + 2]` with `n ≥ 3` satisfies `HasDistinctPrimeDivisors n 3`
(sharp at `n = 2`, `[2, 3, 4]`). -/
theorem hasDistinctPrimeDivisors_length_three_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    HasDistinctPrimeDivisors n 3 := by
  rw [hasDistinctPrimeDivisors_iff_smoothKernel_hall (by omega)]
  intro T hT
  have hsub_two : T.biUnion Nat.primeFactors ⊆ {2} := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨x, hxT, hpx⟩
    have hlt3 : p < 3 := (mem_smoothKernel.mp (hT hxT)).2 p hpx
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpx).two_le
    rw [Finset.mem_singleton]
    omega
  have hTB : T ⊆ Finset.Ico n (n + 3) := fun x hx => (mem_smoothKernel.mp (hT hx)).1
  by_cases hle1 : T.card ≤ 1
  · interval_cases h : T.card
    · omega
    · rcases Finset.card_eq_one.mp h with ⟨x, rfl⟩
      have hx_ico := hTB (Finset.mem_singleton_self x)
      have hx2 : 2 ≤ x := by have := Finset.mem_Ico.mp hx_ico; omega
      simpa using one_le_card_primeFactors hx2
  · exfalso
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ T.card)
    have h2 := two_le_card_biUnion_primeFactors_of_card_eq_two (by omega) hn
      (Finset.Subset.trans hST hTB) hScard
    have hS_sub : S.biUnion Nat.primeFactors ⊆ T.biUnion Nat.primeFactors := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨x, hxS, hpx⟩
      exact Finset.mem_biUnion.mpr ⟨x, hST hxS, hpx⟩
    have hS1 : (S.biUnion Nat.primeFactors).card ≤ 1 := by
      calc
        (S.biUnion Nat.primeFactors).card ≤ (T.biUnion Nat.primeFactors).card :=
          Finset.card_le_card hS_sub
        _ ≤ ({2} : Finset ℕ).card := Finset.card_le_card hsub_two
        _ = 1 := by simp
    omega

/-- Grimm's Conjecture holds unconditionally for every composite block of length `k ≤ 3`. -/
theorem grimm_of_length_le_three {n k : ℕ} (hk : k ≤ 3) (hcomp : IsCompositeBlock n k) :
    HasDistinctPrimeDivisors n k := by
  interval_cases k
  · exact hasDistinctPrimeDivisors_length_zero n
  · have h2 := add_two_le_start_of_isCompositeBlock (by decide) hcomp
    exact hasDistinctPrimeDivisors_length_one (by omega)
  · have h2 := add_two_le_start_of_isCompositeBlock (by decide) hcomp
    exact hasDistinctPrimeDivisors_length_two (by omega)
  · have h2 := add_two_le_start_of_isCompositeBlock (by decide) hcomp
    exact hasDistinctPrimeDivisors_length_three_of_three_le (by omega)

end TruthMines.GrimmConjecture
