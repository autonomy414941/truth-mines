module

public import TruthMines.Results.ReciprocalEulerInversion.Differences
public import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Invert the conductor relation in two steps. First expand the original values
in an auxiliary basis with Euler multipliers evaluated on the *full* local
character. In this basis the alternating norm operator has coefficients
given by mixed differences of products of Euler multipliers.
-/

namespace TruthMines.Results.ReciprocalEulerInversion

open Finset

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (E : ℕ → Finset ℕ → R) (F : Finset ℕ → M)

private def aux (s : Finset ℕ) : M :=
  Finset.strongInductionOn (p := fun _ ↦ M) s fun v ih ↦
    F v - ∑ b ∈ v.powerset, if hb : b ⊂ v then
      (∏ i ∈ v \ b, E i v) • ih b hb else 0

private theorem recover (s : Finset ℕ) :
    F s = ∑ b ∈ s.powerset, (∏ i ∈ s \ b, E i s) • aux E F b := by
  rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl s)), show s \ s = ∅ by simp, prod_empty, one_smul]
  nth_rw 1 [aux, Finset.strongInductionOn_eq]
  rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl s)), dite_eq_right (by simp : ¬s ⊂ s),
    zero_add, eq_comm, ← eq_sub_iff_add_eq, sub_right_inj]
  refine sum_congr rfl fun b hb ↦ ?_
  obtain ⟨hne,hb'⟩ := mem_erase.mp hb
  rw [dite_eq_left (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hb',hne⟩)]
  rfl

private theorem regroup {s b : Finset ℕ} (hb : b ⊆ s) (f : Finset ℕ → R) :
    (∑ u ∈ s.powerset with b ⊆ u, (-1 : R) ^ (s \ u).card * f u) =
      diff f b (s \ b) := by
  unfold diff
  refine sum_bij' (fun u _ ↦ u \ b) (fun v _ ↦ b ∪ v) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hu ↦ mem_powerset.mpr (sdiff_subset_sdiff
      (mem_powerset.mp (mem_filter.mp hu).1) (Subset.refl _))
  · exact fun _ hv ↦ mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset hb ((mem_powerset.mp hv).trans sdiff_subset)), subset_union_left⟩
  · exact fun _ hu ↦ union_sdiff_of_subset (mem_filter.mp hu).2
  · intro v hv
    have hd := mem_powerset.mp hv
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h ↦ h.1.resolve_left h.2, fun h ↦ ⟨Or.inr h, (mem_sdiff.mp (hd h)).2⟩⟩
  · intro u hu
    have hb' := (mem_filter.mp hu).2
    have he : (s \ b) \ (u \ b) = s \ u := by
      ext x
      simp only [mem_sdiff]
      exact ⟨fun h ↦ ⟨h.1.1, fun h' ↦ h.2 ⟨h', h.1.2⟩⟩,
        fun h ↦ ⟨⟨h.1, fun h' ↦ h.2 (hb' h')⟩, fun h' ↦ h.2 h'.1⟩⟩
    rw [union_sdiff_of_subset hb', he]

private def entry (s b : Finset ℕ) : R :=
  diff (fun v ↦ ∏ i ∈ s \ b, E i v) b (s \ b)

private theorem composed (s : Finset ℕ) :
    (∑ u ∈ s.powerset, ((-1 : R) ^ (s \ u).card * ∏ i ∈ s \ u, E i u) • F u) =
      ∑ b ∈ s.powerset, entry E s b • aux E F b := by
  let term := fun u b : Finset ℕ ↦
    ((-1 : R) ^ (s \ u).card * ∏ i ∈ s \ b, E i u) • aux E F b
  calc
    _ = ∑ u ∈ s.powerset, ∑ b ∈ s.powerset, if b ⊆ u then term u b else 0 := by
      refine sum_congr rfl fun u hu ↦ ?_
      have hus := mem_powerset.mp hu
      rw [recover E F u, Finset.smul_sum, ← sum_filter]
      have heq : s.powerset.filter (fun b ↦ b ⊆ u) = u.powerset := by
        ext b
        simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
        exact fun h ↦ h.trans hus
      rw [heq]
      refine sum_congr rfl fun b hb ↦ ?_
      have hbu := mem_powerset.mp hb
      have he : (s \ u) ∪ (u \ b) = s \ b := by
        ext x
        simp only [mem_union, mem_sdiff]
        constructor
        · rintro (h|h)
          · exact ⟨h.1, fun h' ↦ h.2 (hbu h')⟩
          · exact ⟨hus h.1,h.2⟩
        · intro h
          by_cases h' : x ∈ u
          · exact Or.inr ⟨h',h.2⟩
          · exact Or.inl ⟨h.1,h'⟩
      unfold term
      rw [← mul_smul, mul_assoc, ← prod_union (sdiff_disjoint.mono_right sdiff_subset), he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b hb ↦ ?_
      rw [← sum_filter, entry, ← regroup (mem_powerset.mp hb), sum_smul]

variable (π : R) (P : Submodule R M) (w : ℕ → ℕ) (h : ℕ) (t : Finset ℕ)

/-- Membership in the indicated power times the period module. -/
@[expose] public def inPower (π : R) (P : Submodule R M) (n : ℕ) (x : M) : Prop :=
  ∃ y ∈ P, x = (π ^ n) • y

public theorem power_sum {ι : Type*} {n : ℕ} {s : Finset ι} {f : ι → M}
    (hf : ∀ i ∈ s, inPower π P n (f i)) : inPower π P n (∑ i ∈ s, f i) := by
  refine sum_induction f _ ?_ ⟨0, P.zero_mem, by simp⟩ hf
  rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact ⟨x+y, P.add_mem hx hy, (smul_add _ _ _).symm⟩

private theorem power_sub {n : ℕ} {x y : M}
    (hx : inPower π P n x) (hy : inPower π P n y) : inPower π P n (x-y) := by
  obtain ⟨x',hx',rfl⟩ := hx
  obtain ⟨y',hy',rfl⟩ := hy
  exact ⟨x'-y', P.sub_mem hx' hy', (smul_sub _ _ _).symm⟩

private theorem power_mono {m n : ℕ} {x : M} (h : n ≤ m) (hx : inPower π P m x) :
    inPower π P n x := by
  obtain ⟨x',hx',rfl⟩ := hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨π ^ k • x',P.smul_mem _ hx', by rw [pow_add, mul_smul]⟩

public theorem power_smul {m n : ℕ} {a : R} {x : M}
    (ha : π ^ m ∣ a) (hx : inPower π P n x) : inPower π P (m+n) (a • x) := by
  obtain ⟨x',hx',rfl⟩ := hx
  obtain ⟨r,rfl⟩ := ha
  exact ⟨r • x', P.smul_mem _ hx', by rw [pow_add, mul_smul, mul_smul, smul_comm r]⟩

private theorem entry_bound (he : ∀ i ∈ t, orderBound π w h t 2 (E i))
    (hdiag : ∀ i ∈ t, ∀ b ⊆ t, i ∉ b → E i (insert i b) = E i b)
    {s b : Finset ℕ} (hs : s ⊆ t) (hb : b ⊂ s) :
    π ^ ((∑ i ∈ s \ b, w i) + 2*h) ∣ entry E s b := by
  have he' := orderBound_prod π w h t 2 E (s \ b)
    (fun i hi ↦ he i (hs (mem_sdiff.mp hi).1)) b (s \ b)
    (by rw [union_sdiff_of_subset hb.1]; exact hs) disjoint_sdiff_self_right
  rcases lt_or_ge (s \ b).card 2 with h1|h2
  · obtain ⟨i, hi, hi'⟩ := exists_of_ssubset hb
    have hpos := card_pos.mpr (show (s \ b).Nonempty from ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩⟩)
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (s \ b).card = 1 by omega)
    have heq := mem_sdiff.mpr (show i ∈ s ∧ i ∉ b from ⟨hi,hi'⟩)
    rw [hj, mem_singleton] at heq
    subst j
    unfold entry
    rw [hj]
    simp only [prod_singleton]
    change _ ∣ diff (E i) b (insert i ∅)
    rw [diff_insert _ _ _ _ (notMem_empty _), diff_empty, diff_empty,
      hdiag i (hs hi) b (hb.1.trans hs) hi', sub_self]
    exact dvd_zero _
  · refine dvd_trans (pow_dvd_pow π ?_) he'
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

public theorem invert (D : Finset ℕ → M) (d : ℕ → ℕ)
    (he : ∀ i ∈ t, orderBound π w h t 2 (E i))
    (hdiag : ∀ i ∈ t, ∀ b ⊆ t, i ∉ b → E i (insert i b) = E i b)
    (hm : ∀ s ⊆ t, (∑ u ∈ s.powerset,
      ((-1 : R) ^ (s \ u).card * ∏ i ∈ s \ u, E i u) • F u) = D s)
    (hg : ∀ s ⊆ t, inPower π P (∑ i ∈ s, w i) (D s))
    (hd : ∀ i ∈ t, d i ≤ w i) (ht : ∀ i ∈ t, π ^ d i ∣ E i t) :
    inPower π P ((∑ i ∈ t, d i) + 2*h)
      (F t - ∑ b ∈ t.powerset, (∏ i ∈ t \ b, E i t) • D b) := by
  have haux : ∀ s ⊆ t, inPower π P ((∑ i ∈ s, w i) + 2*h) (aux E F s - D s) := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hs
      have eq := (hm s hs).symm.trans (composed E F s)
      have diag : entry E s s = 1 := by simp [entry]
      rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl s)), diag, one_smul] at eq
      rw [eq, ← sub_sub, sub_self]
      refine power_sub _ _ ⟨0,P.zero_mem, by simp⟩ (power_sum _ _ fun b hb ↦ ?_)
      obtain ⟨hne, hsub⟩ := mem_erase.mp hb
      have hbs := Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub,hne⟩
      have hbt := hbs.1.trans hs
      have hb' : inPower π P (∑ i ∈ b, w i) (aux E F b) := by
        have hh := power_mono π P (Nat.le_add_right _ _) (ih b hbs hbt)
        convert power_sub π P (hg b hbt) (power_sub π P
          (show inPower π P (∑ i ∈ b, w i) 0 from ⟨0,P.zero_mem, by simp⟩) hh) using 1
        abel
      have hgoal := power_smul π P (entry_bound E π w h t he hdiag hs hbs) hb'
      rw [Nat.add_right_comm, sum_sdiff hbs.1] at hgoal
      exact hgoal
  rw [recover E F t, ← sum_sub_distrib]
  apply power_sum
  intro b hb
  have hbt := mem_powerset.mp hb
  have hprod : π ^ (∑ i ∈ t \ b, d i) ∣ ∏ i ∈ t \ b, E i t := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ fun i hi ↦ ht i (mem_sdiff.mp hi).1
  rw [← smul_sub]
  refine power_mono _ _ ?_ (power_smul π P hprod (haux b hbt))
  rw [← sum_sdiff hbt, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (sum_le_sum fun i hi ↦ hd i (hbt hi)) _) _

end TruthMines.Results.ReciprocalEulerInversion
