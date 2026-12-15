import TruthMines.TripleRendezvous.Deficiency

/-!
# The cost of the remaining decreases in Hall deficiency

This is the high-corank estimate for triple rendezvous. At a constant deficiency,
an optimal mass vector and its short translates satisfy the same matching equations.
Each independent variation uses at least two units of unused capacity. Counting
dimensions, then summing over the remaining deficiency levels, gives the quadratic
estimate of Gonze and Jungers with an arbitrary starting time.
-/

open TruthMines.CernyCubicResetBound
open Finset Module

namespace TruthMines.TripleRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
private lemma codim_one (V : Submodule ℚ (Q → ℚ)) (x : Q) :
    finrank ℚ V ≤ finrank ℚ (V ⊓ LinearMap.ker
      (LinearMap.proj x : (Q → ℚ) →ₗ[ℚ] ℚ) : Submodule ℚ (Q → ℚ)) + 1 := by
  let f : (Q → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj x
  have h := V.finrank_sup_add_finrank_inf_eq (LinearMap.ker f)
  have he := f.finrank_range_add_finrank_ker
  have hu := (V ⊔ LinearMap.ker f : Submodule ℚ (Q → ℚ)).finrank_le
  have hr : finrank ℚ (LinearMap.range f) ≤ 1 := by simpa using f.range.finrank_le
  change finrank ℚ V ≤ finrank ℚ (V ⊓ LinearMap.ker f : Submodule ℚ (Q → ℚ)) + 1
  omega

/-- Each varying coordinate is paired with an opposite variation. The two
coordinates together have two units of spare capacity. -/
private lemma paired_dimension (p : Q → ℚ) (hc : ∀ x, p x ≤ 2)
    (V : Submodule ℚ (Q → ℚ)) (S : Finset Q)
    (hs : ∀ z ∈ V, ∀ x, z x ≠ 0 → x ∈ S)
    (hp : ∀ x, (∀ z ∈ V, z x = 0) ∨
      ∃ y, x ≠ y ∧ p x + p y = 2 ∧ ∀ z ∈ V, z x + z y = 0) :
    2 * (finrank ℚ V : ℚ) ≤ ∑ x ∈ S, (2 - p x) := by
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    by_cases hz : V = ⊥
    · rw [hz]
      simpa using (sum_nonneg fun x (_ : x ∈ S) => sub_nonneg.mpr (hc x))
    obtain ⟨z, hzV, hnz⟩ := V.ne_bot_iff.mp hz
    obtain ⟨x, hx⟩ : ∃ x, z x ≠ 0 := by
      by_contra! h
      exact hnz (funext h)
    have hxS := hs z hzV x hx
    obtain ⟨y, hxy, heq, hpair⟩ := (hp x).resolve_left (fun h => hx (h z hzV))
    have hy : z y ≠ 0 := fun h => hx (by linarith [hpair z hzV])
    have hyS := hs z hzV y hy
    let V' := V ⊓ LinearMap.ker (LinearMap.proj x : (Q → ℚ) →ₗ[ℚ] ℚ)
    have hsub : (S.erase x).erase y ⊂ S :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hxS)
    have hs' : ∀ u ∈ V', ∀ q, u q ≠ 0 → q ∈ (S.erase x).erase y := by
      intro u hu q hq
      have hux : u x = 0 := hu.2
      have huy : u y = 0 := by linarith [hpair u hu.1]
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,
        mem_erase.mpr ⟨by rintro rfl; contradiction, hs u hu.1 q hq⟩⟩
    have hrec := ih _ hsub V' hs' (by
      intro q
      rcases hp q with h | ⟨r, hn, he, h⟩
      · exact .inl fun u hu => h u hu.1
      · exact .inr ⟨r, hn, he, fun u hu => h u hu.1⟩)
    have hdim : (finrank ℚ V : ℚ) ≤ (finrank ℚ V' : ℚ) + 1 := by
      exact_mod_cast codim_one V x
    rw [← add_sum_erase _ _ hxS,
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hxy.symm, hyS⟩ : y ∈ S.erase x)]
    linarith

variable (A : Automaton Q α)

/-- The variations along the orbit of a mass distribution. -/
private noncomputable def variations (p : Q → ℚ) (k : ℕ) : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {z | ∃ w : List α, w.length ≤ k ∧ z = A.pushMap w p - p}

private lemma variation_mem (p : Q → ℚ) {k : ℕ} (u : List α) (h : u.length ≤ k) :
    A.pushMap u p - p ∈ variations A p k :=
  Submodule.subset_span ⟨u, h, rfl⟩

private lemma variations_mono (p : Q → ℚ) : Monotone (variations A p) := by
  intro i j hij
  apply Submodule.span_mono
  rintro z ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans hij, rfl⟩

/-- If the short variations fail to span the full orbit of differences,
their dimension must have increased at every step. -/
private lemma orbit_growth (p : Q → ℚ) (k : ℕ) (u : List α)
    (hu : A.pushMap u p - p ∉ variations A p k) :
    k ≤ finrank ℚ (variations A p k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hm := variations_mono A p (Nat.le_succ k)
    have hne : variations A p k ≠ variations A p (k + 1) := by
      intro he
      apply hu
      rw [← he]
      have hstep (a : α) (z : Q → ℚ) (hz : z ∈ variations A p k) :
          A.pushMap [a] z ∈ variations A p (k + 1) := by
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨w, hw, rfl⟩ := hz
          rw [map_sub, ← A.pushMap_append, ← sub_sub_sub_cancel_right _ _ p]
          exact sub_mem (variation_mem A p (w ++ [a]) (by simpa using hw))
            (variation_mem A p [a] (by simp))
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
      clear ih hu
      induction u using List.reverseRecOn with
      | nil => simp
      | append_singleton w a hw =>
        rw [he, A.pushMap_append]
        have h := add_mem (hstep a _ hw) (variation_mem A p [a] (by simp))
        rwa [map_sub, sub_add_sub_cancel] at h
    exact (ih (fun h => hu (hm h))).trans_lt
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hm hne))

/-- The first `n` steps span all differences along an orbit of rational rows. -/
lemma mem_short_variations (p : Q → ℚ) (u : List α) :
    A.pushMap u p - p ∈ Submodule.span ℚ
      {z | ∃ w : List α, w.length ≤ Fintype.card Q ∧ z = A.pushMap w p - p} := by
  change A.pushMap u p - p ∈ variations A p (Fintype.card Q)
  by_contra hu
  have he : variations A p (Fintype.card Q) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine (Submodule.finrank_le _).antisymm ?_
    rw [finrank_pi]
    exact orbit_growth A p _ u hu
  rw [he] at hu
  exact hu trivial

variable {A}

private lemma deficiency_drop (hsync : A.IsSynchronizing) (hn : 3 ≤ Fintype.card Q)
    {t r : ℕ} (h : NoTriple A (t + r)) (hs : deficiency A (t+r) = deficiency A t) :
    2 * r + deficiency A t ≤ Fintype.card Q := by
  obtain ⟨p, hp, htot⟩ := exists_feasible A (t+r)
  rw [hs] at htot
  obtain ⟨f, hf, hm⟩ := exists_matching A t
  have hshort (w : List α) (hw : w.length ≤ r) (x : Q) :
      A.pushMap w p x + Sum.elim (A.pushMap w p) (fun _ => 0) (f x) = 2 :=
    tight_matching A f hf hm (hp.push h (by omega)) ((push_sum A w p).trans htot) x
  have hbase (x : Q) : p x + Sum.elim p (fun _ => 0) (f x) = 2 := by
    simpa using hshort [] (Nat.zero_le r) x
  let V := variations A p r
  have heq (x : Q) (z : Q → ℚ) (hz : z ∈ V) :
      z x + Sum.elim z (fun _ => 0) (f x) = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      have h₁ := hshort w hw x
      have h₂ := hbase x
      cases hfx : f x <;> simp [hfx] at h₁ h₂ ⊢ <;> linarith
    | zero => cases f x <;> simp
    | add z z' _ _ hz hz' =>
      cases hfx : f x <;> simp [hfx] at hz hz' ⊢ <;> linarith
    | smul a z _ hz =>
      cases hfx : f x <;> simp [hfx] at hz ⊢
      · rw [← mul_add, hz, mul_zero]
      · simp [hz]
  have hdim : 2 * (finrank ℚ V : ℚ) ≤ ∑ x, (2 - p x) := by
    apply paired_dimension p hp.cap V univ (fun _ _ x _ => mem_univ x)
    intro x
    have hb := hbase x
    cases hfx : f x with
    | inl y =>
      exact .inr ⟨y, (hm x y hfx).1, by simpa [hfx] using hb,
        fun z hz => by simpa [hfx] using heq x z hz⟩
    | inr j => exact .inl fun z hz => by simpa [hfx] using heq x z hz
  obtain ⟨w, y, hw⟩ := hsync
  have hreset : A.pushMap w p y = (Fintype.card Q : ℚ) + deficiency A t := by
    have hs' : univ.filter (fun x => A.eval x w = y) = univ := by ext; simp [hw]
    change (∑ x ∈ univ.filter (fun x => A.eval x w = y), p x) = _
    rwa [hs']
  have hout : A.pushMap w p - p ∉ V := by
    intro hv
    have he := heq y _ hv
    have hb := hbase y
    have hn' : 3 ≤ (Fintype.card Q : ℚ) := by exact_mod_cast hn
    cases hfy : f y with
    | inl x =>
      simp [hfy] at he hb
      linarith [push_nonneg hp.nonneg A w x, Nat.cast_nonneg (α := ℚ) (deficiency A t)]
    | inr j =>
      simp [hfy] at he hb
      linarith [Nat.cast_nonneg (α := ℚ) (deficiency A t)]
  have hlow : (r : ℚ) ≤ finrank ℚ V := by exact_mod_cast orbit_growth A p r w hout
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, htot] at hdim
  have : 2 * (r : ℚ) + deficiency A t ≤ Fintype.card Q := by linarith
  exact_mod_cast this

private lemma time_from_deficiency (hsync : A.IsSynchronizing) (hn : 3 ≤ Fintype.card Q)
    {T : ℕ} (h : NoTriple A T) (L : ℕ) :
    4 * T + (Fintype.card Q - deficiency A L) ^ 2 +
      4 * (Fintype.card Q - deficiency A L) ≤
    4 * L + Fintype.card Q ^ 2 + 6 * Fintype.card Q := by
  let n := Fintype.card Q
  let k := n - deficiency A L
  let r := k / 2 + 1
  have hkn : k ≤ n := Nat.sub_le _ _
  by_cases ht : L + r ≤ T
  · have hlt : deficiency A (L + r) < deficiency A L := by
      refine lt_of_le_of_ne (deficiency_antitone A (Nat.le_add_right L r)) ?_
      intro heq
      have hh := deficiency_drop hsync hn (h.mono ht) heq
      dsimp [r, k, n] at hh
      omega
    have hc := deficiency_le_card A L
    have hg : k + 1 ≤ n - deficiency A (L+r) := by
      dsimp [k, n]
      omega
    have hstep : 4 * r ≤ 2 * k + 4 := by dsimp [r]; omega
    have hsq := Nat.pow_le_pow_left hg 2
    have ih := time_from_deficiency hsync hn h (L+r)
    change 4*T + k^2 + 4*k ≤ 4*L + n^2 + 6*n
    change 4*T + (n - deficiency A (L+r))^2 + 4*(n - deficiency A (L+r)) ≤
      4*(L+r) + n^2 + 6*n at ih
    linarith
  · have htail : 4 * T ≤ 4 * L + 2 * k := by dsimp [r] at ht; omega
    have hsq := Nat.pow_le_pow_left hkn 2
    change 4*T + k^2 + 4*k ≤ 4*L + n^2 + 6*n
    omega
termination_by T - L
decreasing_by dsimp [r] at *; omega

/-- If no triple has met through time `T`, the defect achieved by time `L` limits
how much time is left before the first triple. -/
theorem high_corank_bound [Nonempty Q] (hsync : A.IsSynchronizing)
    (hn : 3 ≤ Fintype.card Q) {T L : ℕ} (h : NoTriple A T) (ht : L ≤ T) :
    4 * T + 4 * A.maxCorankAtLength L ^ 2 ≤
      Fintype.card Q ^ 2 + 4 * L + 6 * Fintype.card Q := by
  obtain ⟨v, hv, _, hcard⟩ := A.exists_word_maxCorankAtLength hsync L
  obtain ⟨p, hp, hsum⟩ := exists_feasible A L
  have hcap := hp.sum_le_rank (h.mono ht) hv
  rw [hsum] at hcap
  have hnat : Fintype.card Q + deficiency A L ≤ 2 * (A.image univ v).card := by
    exact_mod_cast hcap
  have hl : 2 * A.maxCorankAtLength L ≤ Fintype.card Q - deficiency A L := by omega
  have hsq := Nat.pow_le_pow_left hl 2
  have hu := time_from_deficiency hsync hn h L
  linarith

end TruthMines.TripleRendezvous
