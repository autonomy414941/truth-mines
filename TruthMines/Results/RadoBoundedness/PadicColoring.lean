module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.RadoBoundedness.Defs

/-!
# p-adic Circular Colouring Lemmas for Three-Variable Equations

This module proves three p-adic colouring lemmas for homogeneous three-variable linear equations
`a₁ x₁ + a₂ x₂ + a₃ x₃ = 0` over positive integers:

1. `avoidsThree_of_distinct_vp` (Fox–Kleitman Lemma 4): distinct p-adic valuations give a
   4-colouring via a greedy colouring of the 3-generator difference graph on `ℕ`.
2. `avoidsThree_of_two_equal_vp` (3-fold circular strengthening of Fox–Kleitman Lemma 5):
   if `0 = v_p(c) < d = v_p(a) = v_p(b)` and `3 * v_p(a + b) ≤ (M - 3) * d`, an `M`-colouring
   exists via `((3 * v_p(n)) / d + C₁(u_p(n))) mod M`.
3. `avoidsThree_of_one_pos_vp` (3-fold circular strengthening of Fox–Kleitman Lemma 6):
   if `0 = v_p(a) = v_p(b) ≤ v_p(a + b) < C = v_p(c)` and `(M - 3) * v_p(a + b) ≤ (M - 6) * C`,
   an `M`-colouring exists via `((3 * v_p(n)) / (C - v_p(a + b)) + C₁(u_p(n))) mod M`.

For `M = 12`, these yield three exact prime-valuation and integer-product inequalities used to
eliminate all non-Archimedean regimes in `MainBound`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-! ## Valuation helpers on `ℤ` -/

/-- The `p`-adic valuation of an integer, defined as the `p`-factorization of its absolute value. -/
def vp (p : ℕ) (a : ℤ) : ℕ := a.natAbs.factorization p

lemma vp_neg (p : ℕ) (a : ℤ) : vp p (-a) = vp p a := by
  simp [vp]

lemma vp_natCast (p n : ℕ) : vp p (n : ℤ) = n.factorization p := by
  simp [vp]

lemma vp_mul {p : ℕ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    vp p (a * b) = vp p a + vp p b := by
  unfold vp
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)]
  simp

lemma pow_dvd_iff_le_vp {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) (k : ℕ) :
    ((p ^ k : ℕ) : ℤ) ∣ a ↔ k ≤ vp p a := by
  rw [Int.natCast_dvd, hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)]
  rfl

lemma pow_vp_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    ((p ^ vp p a : ℕ) : ℤ) ∣ a :=
  (pow_dvd_iff_le_vp hp ha (vp p a)).mpr le_rfl

lemma not_pow_vp_succ_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    ¬ ((p ^ (vp p a + 1) : ℕ) : ℤ) ∣ a := by
  rw [pow_dvd_iff_le_vp hp ha]
  omega

lemma vp_add_eq_left {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : vp p a < vp p b) : vp p (a + b) = vp p a := by
  have hd_a : ((p ^ vp p a : ℕ) : ℤ) ∣ a := pow_vp_dvd hp ha
  have hd_b : ((p ^ (vp p a + 1) : ℕ) : ℤ) ∣ b :=
    (pow_dvd_iff_le_vp hp hb _).mpr hlt
  have hd_b' : ((p ^ vp p a : ℕ) : ℤ) ∣ b :=
    (pow_dvd_iff_le_vp hp hb _).mpr (Nat.le_of_lt hlt)
  have hne : a + b ≠ 0 := by
    intro h0
    have hdiv : ((p ^ (vp p a + 1) : ℕ) : ℤ) ∣ a := by
      have ha_eq : a = -b := by linarith
      conv_rhs => rw [ha_eq]
      exact dvd_neg.mpr hd_b
    exact not_pow_vp_succ_dvd hp ha hdiv
  have hle : vp p a ≤ vp p (a + b) :=
    (pow_dvd_iff_le_vp hp hne _).mp (dvd_add hd_a hd_b')
  have hlt' : ¬ (vp p a + 1 ≤ vp p (a + b)) := by
    intro hge
    have hd_ab : ((p ^ (vp p a + 1) : ℕ) : ℤ) ∣ a + b :=
      (pow_dvd_iff_le_vp hp hne _).mpr hge
    have hd_a' : ((p ^ (vp p a + 1) : ℕ) : ℤ) ∣ a := by
      have ha_eq : a = (a + b) - b := by ring
      conv_rhs => rw [ha_eq]
      exact dvd_sub hd_ab hd_b
    exact not_pow_vp_succ_dvd hp ha hd_a'
  omega

lemma min_le_vp_add {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) : min (vp p a) (vp p b) ≤ vp p (a + b) := by
  rw [← pow_dvd_iff_le_vp hp hab]
  exact dvd_add
    ((pow_dvd_iff_le_vp hp ha _).mpr (min_le_left _ _))
    ((pow_dvd_iff_le_vp hp hb _).mpr (min_le_right _ _))

lemma eq_pow_mul_ediv {p k : ℕ} {a : ℤ} (h : ((p ^ k : ℕ) : ℤ) ∣ a) :
    a = ((p ^ k : ℕ) : ℤ) * (a / ((p ^ k : ℕ) : ℤ)) :=
  (Int.mul_ediv_cancel' h).symm

lemma vp_ediv_pow {p k : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) (hk : k ≤ vp p a) :
    a / ((p ^ k : ℕ) : ℤ) ≠ 0 ∧ vp p (a / ((p ^ k : ℕ) : ℤ)) = vp p a - k := by
  have hd : ((p ^ k : ℕ) : ℤ) ∣ a := (pow_dvd_iff_le_vp hp ha k).mpr hk
  have heq : a = ((p ^ k : ℕ) : ℤ) * (a / ((p ^ k : ℕ) : ℤ)) := eq_pow_mul_ediv hd
  have hne : a / ((p ^ k : ℕ) : ℤ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heq; exact ha heq
  have hp_ne : ((p ^ k : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
  have hmul := vp_mul (p := p) hp_ne hne
  rw [← heq, vp_natCast, hp.factorization_pow] at hmul
  simp only [Finsupp.single_eq_same] at hmul
  exact ⟨hne, by omega⟩

lemma isUnit_intCast_zmod_of_vp_zero {p k : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0)
    (hvp : vp p a = 0) : IsUnit (a : ZMod (p ^ k)) := by
  have hndvd : ¬ p ∣ a.natAbs := by
    intro hd
    have h1 : 1 ≤ vp p a := by
      unfold vp
      exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)).mp (by simpa using hd)
    omega
  have hcop : Nat.Coprime a.natAbs (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  have hu : IsUnit (a.natAbs : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq a with h | h
  · rw [h]; simpa using hu
  · rw [show a = -(a.natAbs : ℤ) by omega]; simpa using hu.neg

/-! ## 3-colouring of a cyclic-generator Cayley graph on a finite group -/

private lemma cayley_orbit_coordinates {G : Type*} [Group G] [Fintype G] (g : G)
    (rep : G → G) (hrep_rel : ∀ x, ∃ n : ℕ, g ^ n * rep x = x)
    (hrep_mul : ∀ x, rep (g*x) = rep x) :
    ∃ idx : G → ℕ, (∀ x, idx x < orderOf g) ∧ (∀ x, g ^ idx x * rep x = x) ∧
      ∀ x, idx (g*x) = (idx x + 1) % orderOf g := by
  classical
  let d := orderOf g
  have hd_pos : 0 < d := orderOf_pos g
  have hex_lt : ∀ x : G, ∃ j : ℕ, j < d ∧ g ^ j * rep x = x := by
    intro x
    rcases hrep_rel x with ⟨n, hn⟩
    refine ⟨n % d, Nat.mod_lt n hd_pos, ?_⟩
    rw [pow_mod_orderOf, hn]
  let idx : G → ℕ := fun x => Classical.choose (hex_lt x)
  have hidx_lt : ∀ x : G, idx x < d := fun x => (Classical.choose_spec (hex_lt x)).1
  have hidx_eq : ∀ x : G, g ^ idx x * rep x = x := fun x => (Classical.choose_spec (hex_lt x)).2
  have hidx_uniq : ∀ (x : G) (j : ℕ), j < d → g ^ j * rep x = x → j = idx x := by
    intro x j hj hgx
    have heq : g ^ j = g ^ idx x := mul_right_cancel (hgx.trans (hidx_eq x).symm)
    exact pow_injOn_Iio_orderOf hj (hidx_lt x) heq
  have hidx_mul : ∀ x : G, idx (g * x) = (idx x + 1) % d := by
    intro x
    symm
    apply hidx_uniq (g * x) ((idx x + 1) % d) (Nat.mod_lt _ hd_pos)
    rw [hrep_mul x, pow_mod_orderOf, pow_succ', mul_assoc, hidx_eq x]
  exact ⟨idx, hidx_lt, hidx_eq, hidx_mul⟩

/-- A chosen representative of each orbit receives tag two. All other vertices
receive alternating tags along the orbit. -/
lemma cayley_three_coloring_of_rep {G : Type*} [Group G] [Fintype G] {g : G} (hg : g ≠ 1)
    (rep : G → G) (hrep_rel : ∀ x, ∃ n : ℕ, g ^ n * rep x = x)
    (hrep_mul : ∀ x, rep (g*x) = rep x) :
    ∃ C : G → Fin 3, (∀ u, C (g*u) ≠ C u) ∧ ∀ u, C u = 2 → u = rep u := by
  classical
  let d := orderOf g
  have hd_pos : 0 < d := orderOf_pos g
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    exact hg (orderOf_eq_one_iff.mp hd1)
  obtain ⟨idx, hidx_lt, hidx_eq, hidx_mul⟩ := cayley_orbit_coordinates g rep hrep_rel hrep_mul
  let f (j : ℕ) : Fin 3 := if j = 0 then 2 else ⟨j % 2, by omega⟩
  refine ⟨fun x => f (idx x), ?_, ?_⟩
  · intro x hc
    change f (idx (g*x)) = f (idx x) at hc
    have hv := congrArg Fin.val hc
    rw [hidx_mul] at hv
    have hlt := hidx_lt x
    by_cases hlast : idx x + 1 = d
    · rw [hlast, Nat.mod_self] at hv
      simp [f, show idx x ≠ 0 by omega] at hv
      omega
    · rw [Nat.mod_eq_of_lt (show idx x + 1 < d by omega)] at hv
      simp only [f] at hv
      split_ifs at hv <;> dsimp at hv <;> omega
  · intro x hc
    change f (idx x) = 2 at hc
    have hi : idx x = 0 := by
      by_contra hn
      have h := congrArg Fin.val hc
      simp [f, hn] at h
      omega
    simpa [hi] using (hidx_eq x).symm

private lemma cayley_orbit_representatives {G : Type*} [Group G] [Fintype G] (g : G) :
    ∃ rep : G → G, (∀ x, ∃ n : ℕ, g^n * rep x = x) ∧ (∀ x, rep (g*x) = rep x) := by
  classical
  let d := orderOf g
  have hd_pos : 0 < d := orderOf_pos g
  let r : G → G → Prop := fun x y => ∃ n : ℕ, g ^ n * x = y
  have hr_refl : ∀ x, r x x := fun x => ⟨0, by simp⟩
  have hr_symm : ∀ {x y}, r x y → r y x := by
    intro x y ⟨n, hn⟩
    refine ⟨(d - n % d) % d, ?_⟩
    rw [← hn, ← mul_assoc, ← pow_add]
    have hmod : ((d - n % d) % d + n) % d = 0 := by
      have hlt : n % d < d := Nat.mod_lt n hd_pos
      have : (d - n % d) % d + n % d ≡ 0 [MOD d] := by
        rw [Nat.ModEq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        simp
      simpa [Nat.ModEq, Nat.add_mod] using this
    rw [← pow_mod_orderOf, hmod, pow_zero, one_mul]
  have hr_trans : ∀ {x y z}, r x y → r y z → r x z := by
    intro x y z ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨m + n, by rw [pow_add, mul_assoc, hn, hm]⟩
  let s : Setoid G := ⟨r, ⟨hr_refl, @hr_symm, @hr_trans⟩⟩
  let rep : G → G := fun x => @Quotient.out G s (Quotient.mk s x)
  have hrep_rel : ∀ x : G, r (rep x) x := fun x => @Quotient.mk_out G s x
  have hrep_mul : ∀ x : G, rep (g * x) = rep x := by
    intro x
    change @Quotient.out G s (Quotient.mk s (g * x)) = @Quotient.out G s (Quotient.mk s x)
    congr 1
    exact Quotient.sound (hr_symm ⟨1, by simp⟩)
  exact ⟨rep, hrep_rel, hrep_mul⟩

/-- The parity of the orbit index properly colours each cycle of even length. -/
lemma cayley_two_coloring_of_even_order {G : Type*} [Group G] [Fintype G] {g : G}
    (hg : 2 ∣ orderOf g) : ∃ C : G → Fin 2, ∀ u, C (g*u) ≠ C u := by
  obtain ⟨rep, hrep, hmul⟩ := cayley_orbit_representatives g
  obtain ⟨idx, _, _, hstep⟩ := cayley_orbit_coordinates g rep hrep hmul
  refine ⟨fun x => ⟨idx x % 2, by omega⟩, ?_⟩
  intro x hc
  have hv := congrArg Fin.val hc
  change idx (g*x) % 2 = idx x % 2 at hv
  rw [hstep, Nat.mod_mod_of_dvd _ hg] at hv
  omega

/-- Any finite group `G` with a non-identity element `g ≠ 1` admits a 3-colouring with
`C (g * u) ≠ C u` for every `u : G`. -/
lemma cayley_three_coloring {G : Type*} [Group G] [Fintype G] {g : G} (hg : g ≠ 1) :
    ∃ C : G → Fin 3, ∀ u : G, C (g * u) ≠ C u := by
  obtain ⟨rep, hrep_rel, hrep_mul⟩ := cayley_orbit_representatives g
  obtain ⟨C, hC, _⟩ := cayley_three_coloring_of_rep hg rep hrep_rel hrep_mul
  exact ⟨C,hC⟩

/-! ## Greedy 4-colouring of a 3-generator difference graph on `ℕ` -/

/-- For any three positive integers `d₁, d₂, d₃`, there is a 4-colouring of `ℕ` avoiding
monochromatic pairs at distances `d₁, d₂, d₃`. -/
lemma diff_graph_four_coloring {d₁ d₂ d₃ : ℕ} :
    ∃ col : ℕ → Fin 4, ∀ m n : ℕ, m < n →
      (n - m = d₁ ∨ n - m = d₂ ∨ n - m = d₃) → col m ≠ col n := by
  classical
  have hex_free : ∀ (f : ℕ → Fin 4) (n : ℕ),
      ∃ c : Fin 4, c ≠ f (n - d₁) ∧ c ≠ f (n - d₂) ∧ c ≠ f (n - d₃) := by
    intro f n
    let S : Finset (Fin 4) := {f (n - d₁), f (n - d₂), f (n - d₃)}
    have hcard : S.card < (Finset.univ : Finset (Fin 4)).card := by
      have hle : S.card ≤ 3 := by
        calc S.card
            ≤ ({f (n - d₂), f (n - d₃)} : Finset (Fin 4)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({f (n - d₃)} : Finset (Fin 4)).card + 1 + 1 := by
              gcongr; exact Finset.card_insert_le _ _
          _ ≤ 3 := by simp
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨c, ?_, ?_, ?_⟩
    · intro h; exact hc (by simp [S, h])
    · intro h; exact hc (by simp [S, h])
    · intro h; exact hc (by simp [S, h])
  let step : (ℕ → Fin 4) → ℕ → Fin 4 := fun f n => Classical.choose (hex_free f n)
  let seq : ℕ → ℕ → Fin 4 := Nat.rec (fun _ => 0) (fun n f m => if m = n then step f n else f m)
  have hseq_stable : ∀ (k m : ℕ), m < k → seq k m = seq (m + 1) m := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm
      by_cases hmk : m = k
      · subst hmk; rfl
      · have hlt : m < k := by omega
        change (if m = k then step (seq k) k else seq k m) = seq (m + 1) m
        rw [if_neg hmk]
        exact ih m hlt
  let col : ℕ → Fin 4 := fun m => seq (m + 1) m
  refine ⟨col, fun m n hmn hdiff => ?_⟩
  have hcol_n : col n = step (seq n) n := by
    change (if n = n then step (seq n) n else seq n n) = step (seq n) n
    simp
  have hspec := Classical.choose_spec (hex_free (seq n) n)
  have hcol_m : col m = seq n m := (hseq_stable n m hmn).symm
  rw [hcol_m, hcol_n]
  rcases hdiff with h | h | h
  · have hm_eq : m = n - d₁ := by omega
    rw [hm_eq]; exact hspec.1.symm
  · have hm_eq : m = n - d₂ := by omega
    rw [hm_eq]; exact hspec.2.1.symm
  · have hm_eq : m = n - d₃ := by omega
    rw [hm_eq]; exact hspec.2.2.symm

/-! ## Circular modular gap lemma -/

private lemma add_mod_eq_imp_zero {a d M : ℕ} (hM : 0 < M) (hd : d < M)
    (h : (a + d) % M = a % M) : d = 0 := by
  have h1 : (a % M + d) % M = a % M := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hd] using h
  have ha : a % M < M := Nat.mod_lt a hM
  by_cases hsum : a % M + d < M
  · rw [Nat.mod_eq_of_lt hsum] at h1; omega
  · have hsub : a % M + d - M < M := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h1
    omega

private lemma eq_of_add_mod_eq {base c₁ c₂ M k : ℕ} (hM : k ≤ M) (hc₁ : c₁ < k) (hc₂ : c₂ < k)
    (h : (base + c₁) % M = (base + c₂) % M) : c₁ = c₂ := by
  rcases le_total c₁ c₂ with hle | hle
  · have hd : c₂ - c₁ = 0 :=
      add_mod_eq_imp_zero (a := base + c₁) (d := c₂ - c₁) (M := M) (by omega) (by omega) (by
        have heq : base + c₁ + (c₂ - c₁) = base + c₂ := by omega
        rw [heq, h])
    omega
  · have hd : c₁ - c₂ = 0 :=
      add_mod_eq_imp_zero (a := base + c₂) (d := c₁ - c₂) (M := M) (by omega) (by omega) (by
        have heq : base + c₂ + (c₁ - c₂) = base + c₁ := by omega
        rw [heq, h.symm])
    omega

private lemma mod_ne_of_between {q₁ q₂ c₁ c₂ M k : ℕ} (hM : 2*k ≤ M)
    (hc₁ : c₁ < k) (hc₂ : c₂ < k) (hlo : q₁ + k ≤ q₂) (hhi : q₂ ≤ q₁ + (M - k)) :
    (q₁ + c₁) % M ≠ (q₂ + c₂) % M := by
  intro hmod
  have hd_pos : 0 < (q₂ + c₂) - (q₁ + c₁) := by omega
  have hd_lt : (q₂ + c₂) - (q₁ + c₁) < M := by omega
  have hsum : (q₁ + c₁) + ((q₂ + c₂) - (q₁ + c₁)) = q₂ + c₂ := by omega
  have hd0 := add_mod_eq_imp_zero (a := q₁ + c₁) (d := (q₂ + c₂) - (q₁ + c₁))
    (by omega) hd_lt (by rw [hsum, hmod.symm])
  omega

private lemma circular_gap_ne {k A B M v₁ v₂ c₁ c₂ : ℕ}
    (hA : 0 < A) (hM : 2*k ≤ M) (hAB : k * B ≤ (M - k) * A)
    (hlo : v₁ + A ≤ v₂) (hhi : v₂ ≤ v₁ + B) (hc₁ : c₁ < k) (hc₂ : c₂ < k) :
    ((k * v₁) / A + c₁) % M ≠ ((k * v₂) / A + c₂) % M := by
  set q₁ := (k * v₁) / A
  set q₂ := (k * v₂) / A
  have hq₁_mul : q₁ * A ≤ k * v₁ := Nat.div_mul_le_self _ _
  have hq₁_lt : k * v₁ < (q₁ + 1) * A := by
    rw [mul_comm (q₁ + 1)]
    exact Nat.lt_mul_div_succ _ hA
  have hq₂_ge : q₁ + k ≤ q₂ := by
    apply (Nat.le_div_iff_mul_le hA).mpr
    calc (q₁ + k)*A = q₁*A + k*A := add_mul _ _ _
         _ ≤ k*(v₁ + A) := by rw [mul_add]; omega
         _ ≤ k*v₂ := Nat.mul_le_mul_left k hlo
  have hq₂_le : q₂ ≤ q₁ + (M - k) := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hA).mpr
    calc k*v₂ ≤ k*(v₁+B) := Nat.mul_le_mul_left k hhi
         _ = k*v₁ + k*B := mul_add _ _ _
         _ < (q₁+1)*A + (M-k)*A := by omega
         _ = (q₁ + (M-k) + 1)*A := by ring
  exact mod_ne_of_between hM hc₁ hc₂ hq₂_ge hq₂_le

/-! ## Fox–Kleitman Lemma 4: distinct `p`-adic valuations give a 4-colouring -/

/-- Fox–Kleitman Lemma 4: if `0 = v_p(a) < v_p(b) < v_p(c)`, then `a x + b y + c z = 0`
admits a 4-colouring of `ℕ` without monochromatic positive solutions. -/
theorem avoidsThree_of_distinct_vp {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hva : vp p a = 0) (hvb : 0 < vp p b) (hvbc : vp p b < vp p c) :
    AvoidsThree a b c 4 := by
  obtain ⟨C', hC'⟩ := diff_graph_four_coloring (d₁ := vp p b) (d₂ := vp p c) (d₃ := vp p c - vp p b)
  refine ⟨fun n => C' (n.factorization p), fun x y z hx hy hz hxy hyz heq => ?_⟩
  have hx0 : (x : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hx)
  have hy0 : (y : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hy)
  have hz0 : (z : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hz)
  have hax0 : a * x ≠ 0 := mul_ne_zero ha hx0
  have hby0 : b * y ≠ 0 := mul_ne_zero hb hy0
  have hcz0 : c * z ≠ 0 := mul_ne_zero hc hz0
  set vx := x.factorization p
  set vy := y.factorization p
  set vz := z.factorization p
  have hvax : vp p (a * x) = vx := by rw [vp_mul ha hx0, hva, vp_natCast, zero_add]
  have hvby : vp p (b * y) = vp p b + vy := by rw [vp_mul hb hy0, vp_natCast]
  have hvcz : vp p (c * z) = vp p c + vz := by rw [vp_mul hc hz0, vp_natCast]
  have hne_ab : vp p (a * x) ≠ vp p (b * y) := by
    intro h
    have hlt : vy < vx := by omega
    exact hC' vy vx hlt (Or.inl (by omega)) hxy.symm
  have hne_ac : vp p (a * x) ≠ vp p (c * z) := by
    intro h
    have hlt : vz < vx := by omega
    exact hC' vz vx hlt (Or.inr (Or.inl (by omega))) (hxy.trans hyz).symm
  have hne_bc : vp p (b * y) ≠ vp p (c * z) := by
    intro h
    have hlt : vz < vy := by omega
    exact hC' vz vy hlt (Or.inr (Or.inr (by omega))) hyz.symm
  have hsum_ne : a * x + b * y ≠ 0 := by
    intro h0
    have h1 : a * x = -(b * y) := by linarith
    have := congrArg (vp p) h1
    rw [vp_neg] at this
    exact hne_ab this
  have hvab : vp p (a * x + b * y) = min (vp p (a * x)) (vp p (b * y)) := by
    rcases lt_or_gt_of_ne hne_ab with hlt | hgt
    · rw [vp_add_eq_left hp hax0 hby0 hlt, min_eq_left (Nat.le_of_lt hlt)]
    · rw [add_comm, vp_add_eq_left hp hby0 hax0 hgt, min_eq_right (Nat.le_of_lt hgt)]
  have heq' : a * x + b * y = -(c * z) := by linarith
  have hveq := congrArg (vp p) heq'
  rw [vp_neg, hvab] at hveq
  rcases min_cases (vp p (a * x)) (vp p (b * y)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · exact hne_ac (hmin.symm.trans hveq)
  · exact hne_bc (hmin.symm.trans hveq)

/-! ## Shared helper for ZMod unit coloring -/

private lemma unit_mul_eq_of_sum_zero {Q : ℕ} [NeZero Q] {a₀ b₀ : ℤ}
    (ua₀ ub₀ : (ZMod Q)ˣ) (hua₀ : (ua₀ : ZMod Q) = (a₀ : ZMod Q))
    (hub₀ : (ub₀ : ZMod Q) = (b₀ : ZMod Q))
    {ux uy : ℕ} (uux uuy : (ZMod Q)ˣ)
    (hux : (uux : ZMod Q) = (ux : ZMod Q)) (huy : (uuy : ZMod Q) = (uy : ZMod Q))
    (h0 : ((a₀ * (ux : ℤ) + b₀ * (uy : ℤ) : ℤ) : ZMod Q) = 0) :
    uuy = (-ua₀ * ub₀⁻¹) * uux := by
  apply Units.ext
  push_cast at h0
  have h1 : (ua₀ : ZMod Q) * (uux : ZMod Q) + (ub₀ : ZMod Q) * (uuy : ZMod Q) = 0 := by
    rw [hua₀, hub₀, hux, huy]; exact h0
  have h2 : (ub₀ : ZMod Q) * (uuy : ZMod Q) = -((ua₀ : ZMod Q) * (uux : ZMod Q)) :=
    eq_neg_of_add_eq_zero_right h1
  have h3 := congrArg (fun t : ZMod Q => ((ub₀⁻¹ : (ZMod Q)ˣ) : ZMod Q) * t) h2
  rw [← mul_assoc, Units.inv_mul, one_mul] at h3
  rw [h3]
  simp only [Units.val_mul, Units.val_neg]
  ring

private lemma neg_mul_inv_ne_one {p e : ℕ} (hp : p.Prime) {a₀ b₀ : ℤ} (hab₀ : a₀ + b₀ ≠ 0)
    (hvab₀ : vp p (a₀ + b₀) = e)
    (ua₀ ub₀ : (ZMod (p ^ (e + 1)))ˣ)
    (hua₀ : (ua₀ : ZMod (p ^ (e + 1))) = (a₀ : ZMod (p ^ (e + 1))))
    (hub₀ : (ub₀ : ZMod (p ^ (e + 1))) = (b₀ : ZMod (p ^ (e + 1)))) :
    -ua₀ * ub₀⁻¹ ≠ 1 := by
  intro hg1
  have h1 : (-(ua₀ : ZMod (p ^ (e + 1))) * ((ub₀⁻¹ : (ZMod (p ^ (e + 1)))ˣ) : ZMod (p ^ (e + 1)))) = 1 := by
    simpa [Units.val_mul, Units.val_neg] using congrArg Units.val hg1
  have h2 := congrArg (fun t : ZMod (p ^ (e + 1)) => t * (ub₀ : ZMod (p ^ (e + 1)))) h1
  rw [mul_assoc, Units.inv_mul, mul_one, one_mul, hua₀, hub₀] at h2
  have h3 : ((a₀ + b₀ : ℤ) : ZMod (p ^ (e + 1))) = 0 := by
    push_cast
    rw [← h2, add_neg_cancel]
  have hdvd : ((p ^ (e + 1) : ℕ) : ℤ) ∣ a₀ + b₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
  have hle : e + 1 ≤ vp p (a₀ + b₀) := (pow_dvd_iff_le_vp hp hab₀ (e + 1)).mp hdvd
  omega

/-- The unit part of a natural number modulo a prime power, with value one at zero. -/
noncomputable def natUnitPart {p k : ℕ} (hp : p.Prime) (n : ℕ) : (ZMod (p ^ k))ˣ :=
  if hn : n = 0 then 1 else
    let v := n.factorization p
    let u : ℕ := n / p ^ v
    have hu_ne : (u : ℤ) ≠ 0 := by
      have hpos : 0 < u := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        (Nat.ordProj_dvd n p)) (pow_pos hp.pos v)
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    have hvu : vp p (u : ℤ) = 0 := by
      rw [vp_natCast]
      have hcop := Nat.coprime_ordCompl hp hn
      exact Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop)
    (isUnit_intCast_zmod_of_vp_zero hp hu_ne hvu).unit

lemma natUnitPart_val {p k : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) :
    ((natUnitPart (k := k) hp n : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
      ((n / p ^ n.factorization p : ℕ) : ZMod (p ^ k)) := by
  simp only [natUnitPart, Nat.pos_iff_ne_zero.mp hn, ↓reduceDIte, IsUnit.unit_spec,
    Int.cast_natCast]

/-! ## Circular strengthening of Fox–Kleitman Lemma 5 (`0 = v_p(c) < v_p(a) = v_p(b)`) -/

/-- Circular valuation colouring with a palette of `k` angular tags. -/
theorem avoidsThree_of_two_equal_vp_with_tags {p M k : ℕ} (hp : p.Prime) (hk : 0 < k) (hM : 2*k ≤ M)
    (tags : ∀ (e : ℕ) (g : (ZMod (p^(e+1)))ˣ), g ≠ 1 →
      ∃ col : (ZMod (p^(e+1)))ˣ → Fin k, ∀ u, col (g*u) ≠ col u)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b ≠ 0)
    (hvc : vp p c = 0) (hd : 0 < vp p a) (hvab_eq : vp p a = vp p b)
    (hbound : k * vp p (a + b) ≤ (M - k) * vp p a) :
    AvoidsThree a b c M := by
  set d := vp p a
  have hvb : vp p b = d := hvab_eq.symm
  have hd_le_L : d ≤ vp p (a + b) := by
    have hmin := min_le_vp_add hp ha hb hab
    simpa [d, hvb] using hmin
  set e := vp p (a + b) - d
  have hde : d + e = vp p (a + b) := by omega
  set a₀ : ℤ := a / ((p ^ d : ℕ) : ℤ)
  set b₀ : ℤ := b / ((p ^ d : ℕ) : ℤ)
  have ha_eq : a = ((p ^ d : ℕ) : ℤ) * a₀ := eq_pow_mul_ediv (pow_vp_dvd hp ha)
  have hb_eq : b = ((p ^ d : ℕ) : ℤ) * b₀ :=
    eq_pow_mul_ediv ((pow_dvd_iff_le_vp hp hb d).mpr (by omega))
  have ⟨ha₀_ne, hva₀⟩ := vp_ediv_pow hp ha le_rfl
  have ⟨hb₀_ne, hvb₀⟩ := vp_ediv_pow hp hb (show d ≤ vp p b by omega)
  simp only [Nat.sub_self] at hva₀
  rw [hvb, Nat.sub_self] at hvb₀
  have hab₀_eq : a + b = ((p ^ d : ℕ) : ℤ) * (a₀ + b₀) := by rw [ha_eq, hb_eq, mul_add]
  have hab₀_ne : a₀ + b₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hab₀_eq; exact hab hab₀_eq
  have hvab₀ : vp p (a₀ + b₀) = e := by
    have hmul := vp_mul (p := p) (Nat.cast_ne_zero.mpr (pow_ne_zero d hp.ne_zero)) hab₀_ne
    rw [← hab₀_eq, vp_natCast, hp.factorization_pow] at hmul
    simp only [Finsupp.single_eq_same] at hmul
    omega
  set Q := p ^ (e + 1)
  have : NeZero Q := ⟨pow_ne_zero (e + 1) hp.ne_zero⟩
  let ua₀ : (ZMod Q)ˣ := (isUnit_intCast_zmod_of_vp_zero hp ha₀_ne hva₀).unit
  let ub₀ : (ZMod Q)ˣ := (isUnit_intCast_zmod_of_vp_zero hp hb₀_ne hvb₀).unit
  have hg_ne : -ua₀ * ub₀⁻¹ ≠ 1 :=
    neg_mul_inv_ne_one hp hab₀_ne hvab₀ ua₀ ub₀ rfl rfl
  obtain ⟨C₁, hC₁⟩ := tags e _ hg_ne
  let col : ℕ → Fin M := fun n =>
    ⟨((k * n.factorization p) / d + (C₁ (natUnitPart (k := e + 1) hp n)).val) % M,
      Nat.mod_lt _ (by omega)⟩
  refine ⟨col, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have hx0 : (x : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hx)
  have hy0 : (y : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hy)
  have hz0 : (z : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hz)
  have hax0 : a * x ≠ 0 := mul_ne_zero ha hx0
  have hby0 : b * y ≠ 0 := mul_ne_zero hb hy0
  have hcz0 : c * z ≠ 0 := mul_ne_zero hc hz0
  set vx := x.factorization p
  set vy := y.factorization p
  set vz := z.factorization p
  have hvax : vp p (a * x) = d + vx := by rw [vp_mul ha hx0, vp_natCast]
  have hvby : vp p (b * y) = d + vy := by rw [vp_mul hb hy0, hvb, vp_natCast]
  have hvcz : vp p (c * z) = vz := by rw [vp_mul hc hz0, hvc, vp_natCast, zero_add]
  have heq_ab : a * x + b * y = -(c * z) := by linarith
  have hab_ne_sol : a * x + b * y ≠ 0 := by rw [heq_ab]; exact neg_ne_zero.mpr hcz0
  have hv_ab_eq_vz : vp p (a * x + b * y) = vz := by rw [heq_ab, vp_neg, hvcz]
  have hcol_xz := congrArg Fin.val (hxy.trans hyz)
  have hcol_yz := congrArg Fin.val hyz
  have hcol_xy := congrArg Fin.val hxy
  rcases lt_trichotomy vx vy with hlt | heqv | hgt
  · have hv := vp_add_eq_left hp hax0 hby0 (by omega)
    rw [hv_ab_eq_vz, hvax] at hv
    exact circular_gap_ne hd hM hbound (by omega) (by omega) (C₁ _).isLt (C₁ _).isLt hcol_xz
  · have hv_ge : d + vx ≤ vz := by
      have hmin := min_le_vp_add hp hax0 hby0 hab_ne_sol
      rw [hv_ab_eq_vz, hvax, hvby, heqv, min_self] at hmin
      omega
    by_cases hhi : vz ≤ vx + vp p (a + b)
    · exact circular_gap_ne hd hM hbound (by omega) hhi (C₁ _).isLt (C₁ _).isLt hcol_xz
    · have hdiv_all : ((p ^ (d + vx + (e + 1)) : ℕ) : ℤ) ∣ a * x + b * y :=
        (pow_dvd_iff_le_vp hp hab_ne_sol _).mpr (by omega)
      set ux : ℕ := x / p ^ vx
      set uy : ℕ := y / p ^ vy
      have hx_eq : (x : ℤ) = ((p ^ vx : ℕ) : ℤ) * (ux : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd x p)).symm
      have hy_eq : (y : ℤ) = ((p ^ vx : ℕ) : ℤ) * (uy : ℤ) := by
        rw [heqv]
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd y p)).symm
      have hfac : a * x + b * y =
          ((p ^ (d + vx) : ℕ) : ℤ) * (a₀ * (ux : ℤ) + b₀ * (uy : ℤ)) := by
        rw [ha_eq, hb_eq, hx_eq, hy_eq, pow_add]
        push_cast; ring
      have hdiv_u : ((Q : ℕ) : ℤ) ∣ a₀ * (ux : ℤ) + b₀ * (uy : ℤ) := by
        rw [hfac, pow_add] at hdiv_all
        push_cast at hdiv_all
        have hpos_p : ((p ^ (d + vx) : ℕ) : ℤ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
        exact (mul_dvd_mul_iff_left hpos_p).mp (by simpa [Q, pow_add] using hdiv_all)
      have hzmod0 : ((a₀ * (ux : ℤ) + b₀ * (uy : ℤ) : ℤ) : ZMod Q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv_u
      have huy_eq : natUnitPart (k := e + 1) hp y = (-ua₀ * ub₀⁻¹) * natUnitPart (k := e + 1) hp x :=
        unit_mul_eq_of_sum_zero ua₀ ub₀ rfl rfl _ _ (natUnitPart_val hp hx) (natUnitPart_val hp hy) hzmod0
      have hC_ne : C₁ (natUnitPart (k := e + 1) hp y) ≠ C₁ (natUnitPart (k := e + 1) hp x) := by
        rw [huy_eq]; exact hC₁ _
      have hcol_xy' : ((k * vy) / d + (C₁ (natUnitPart (k := e + 1) hp x)).val) % M =
          ((k * vy) / d + (C₁ (natUnitPart (k := e + 1) hp y)).val) % M := by
        simpa [col, vx, vy, heqv] using hcol_xy
      have hval_eq := eq_of_add_mod_eq (by omega) (C₁ _).isLt (C₁ _).isLt hcol_xy'
      exact hC_ne (Fin.ext hval_eq.symm)
  · have hv := vp_add_eq_left hp hby0 hax0 (by omega)
    rw [add_comm, hv_ab_eq_vz, hvby] at hv
    exact circular_gap_ne hd hM hbound (by omega) (by omega) (C₁ _).isLt (C₁ _).isLt hcol_yz

/-- 3-fold circular strengthening of Fox–Kleitman Lemma 5:
if `0 = v_p(c) < d = v_p(a) = v_p(b)` and `3 * v_p(a + b) ≤ (M - 3) * d` with `M ≥ 6`,
then `a x + b y + c z = 0` admits an `M`-colouring without monochromatic positive solutions. -/
theorem avoidsThree_of_two_equal_vp {p M : ℕ} (hp : p.Prime) (hM : 6 ≤ M)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b ≠ 0)
    (hvc : vp p c = 0) (hd : 0 < vp p a) (hvab_eq : vp p a = vp p b)
    (hbound : 3 * vp p (a + b) ≤ (M - 3) * vp p a) :
    AvoidsThree a b c M := by
  let : NeZero p := ⟨hp.ne_zero⟩
  exact avoidsThree_of_two_equal_vp_with_tags hp (by decide : 0 < 3) hM
    (fun _ _ hg => cayley_three_coloring hg) ha hb hc hab hvc hd hvab_eq hbound

/-! ## Circular strengthening of Fox–Kleitman Lemma 6 (`0 = v_p(a) = v_p(b) < v_p(c)`) -/

/-- Circular valuation colouring with a palette of `k` angular tags. -/
theorem avoidsThree_of_one_pos_vp_with_tags {p M k : ℕ} (hp : p.Prime) (hk : 0 < k) (hM : 2*k ≤ M)
    (tags : ∀ (e : ℕ) (g : (ZMod (p^(e+1)))ˣ), g ≠ 1 →
      ∃ col : (ZMod (p^(e+1)))ˣ → Fin k, ∀ u, col (g*u) ≠ col u)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : 0 < vp p c)
    (hbound : (M - k) * vp p (a + b) ≤ (M - 2*k) * vp p c) :
    AvoidsThree a b c M := by
  set C := vp p c
  set e := vp p (a + b)
  have hM36 : (M - 2*k) * C + k * C = (M - k) * C := by
    rw [← add_mul]; congr 1; omega
  have hkC : 0 < k*C := Nat.mul_pos hk hvc
  have he_lt_C : e < C := by
    by_contra hge
    have h1 : (M - k) * C ≤ (M - k) * e := Nat.mul_le_mul_left _ (by omega)
    omega
  set A := C - e
  have hA : 0 < A := by omega
  have hAC : k * C ≤ (M - k) * A := by
    have h1 : (M - k) * A + (M - k) * e = (M - k) * C := by
      rw [← mul_add, Nat.sub_add_cancel (Nat.le_of_lt he_lt_C)]
    omega
  set Q := p ^ (e + 1)
  have : NeZero Q := ⟨pow_ne_zero (e + 1) hp.ne_zero⟩
  let ua : (ZMod Q)ˣ := (isUnit_intCast_zmod_of_vp_zero hp ha hva).unit
  let ub : (ZMod Q)ˣ := (isUnit_intCast_zmod_of_vp_zero hp hb hvb).unit
  have hg_ne : -ua * ub⁻¹ ≠ 1 := neg_mul_inv_ne_one hp hab rfl ua ub rfl rfl
  obtain ⟨C₁, hC₁⟩ := tags e _ hg_ne
  let col : ℕ → Fin M := fun n =>
    ⟨((k * n.factorization p) / A + (C₁ (natUnitPart (k := e + 1) hp n)).val) % M,
      Nat.mod_lt _ (by omega)⟩
  refine ⟨col, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have hx0 : (x : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hx)
  have hy0 : (y : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hy)
  have hz0 : (z : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hz)
  have hax0 : a * x ≠ 0 := mul_ne_zero ha hx0
  have hby0 : b * y ≠ 0 := mul_ne_zero hb hy0
  have hcz0 : c * z ≠ 0 := mul_ne_zero hc hz0
  set vx := x.factorization p
  set vy := y.factorization p
  set vz := z.factorization p
  have hvax : vp p (a * x) = vx := by rw [vp_mul ha hx0, hva, vp_natCast, zero_add]
  have hvby : vp p (b * y) = vy := by rw [vp_mul hb hy0, hvb, vp_natCast, zero_add]
  have hvcz : vp p (c * z) = C + vz := by rw [vp_mul hc hz0, vp_natCast]
  have heq_ab : a * x + b * y = -(c * z) := by linarith
  have hab_ne_sol : a * x + b * y ≠ 0 := by rw [heq_ab]; exact neg_ne_zero.mpr hcz0
  have hv_ab_eq_cz : vp p (a * x + b * y) = C + vz := by rw [heq_ab, vp_neg, hvcz]
  have hcol_zx := congrArg Fin.val (hxy.trans hyz).symm
  have hcol_zy := congrArg Fin.val hyz.symm
  have hcol_xy := congrArg Fin.val hxy
  rcases lt_trichotomy vx vy with hlt | heqv | hgt
  · have hv := vp_add_eq_left hp hax0 hby0 (by omega)
    rw [hv_ab_eq_cz, hvax] at hv
    exact circular_gap_ne hA hM hAC (by omega) (by omega) (C₁ _).isLt (C₁ _).isLt hcol_zx
  · have hv_ge : vx ≤ C + vz := by
      have hmin := min_le_vp_add hp hax0 hby0 hab_ne_sol
      rw [hv_ab_eq_cz, hvax, hvby, heqv, min_self] at hmin
      omega
    by_cases hlo : vz + A ≤ vx
    · exact circular_gap_ne hA hM hAC hlo (by omega) (C₁ _).isLt (C₁ _).isLt hcol_zx
    · have hdiv_all : ((p ^ (vx + (e + 1)) : ℕ) : ℤ) ∣ a * x + b * y :=
        (pow_dvd_iff_le_vp hp hab_ne_sol _).mpr (by omega)
      set ux : ℕ := x / p ^ vx
      set uy : ℕ := y / p ^ vy
      have hx_eq : (x : ℤ) = ((p ^ vx : ℕ) : ℤ) * (ux : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd x p)).symm
      have hy_eq : (y : ℤ) = ((p ^ vx : ℕ) : ℤ) * (uy : ℤ) := by
        rw [heqv]
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd y p)).symm
      have hfac : a * x + b * y =
          ((p ^ vx : ℕ) : ℤ) * (a * (ux : ℤ) + b * (uy : ℤ)) := by
        rw [hx_eq, hy_eq]; ring
      have hdiv_u : ((Q : ℕ) : ℤ) ∣ a * (ux : ℤ) + b * (uy : ℤ) := by
        rw [hfac, pow_add] at hdiv_all
        push_cast at hdiv_all
        have hpos_p : ((p ^ vx : ℕ) : ℤ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
        exact (mul_dvd_mul_iff_left hpos_p).mp (by simpa [Q] using hdiv_all)
      have hzmod0 : ((a * (ux : ℤ) + b * (uy : ℤ) : ℤ) : ZMod Q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv_u
      have huy_eq : natUnitPart (k := e + 1) hp y = (-ua * ub⁻¹) * natUnitPart (k := e + 1) hp x :=
        unit_mul_eq_of_sum_zero ua ub rfl rfl _ _ (natUnitPart_val hp hx) (natUnitPart_val hp hy) hzmod0
      have hC_ne : C₁ (natUnitPart (k := e + 1) hp y) ≠ C₁ (natUnitPart (k := e + 1) hp x) := by
        rw [huy_eq]; exact hC₁ _
      have hcol_xy' : ((k * vy) / A + (C₁ (natUnitPart (k := e + 1) hp x)).val) % M =
          ((k * vy) / A + (C₁ (natUnitPart (k := e + 1) hp y)).val) % M := by
        simpa [col, vx, vy, heqv] using hcol_xy
      have hval_eq := eq_of_add_mod_eq (by omega) (C₁ _).isLt (C₁ _).isLt hcol_xy'
      exact hC_ne (Fin.ext hval_eq.symm)
  · have hv := vp_add_eq_left hp hby0 hax0 (by omega)
    rw [add_comm, hv_ab_eq_cz, hvby] at hv
    exact circular_gap_ne hA hM hAC (by omega) (by omega) (C₁ _).isLt (C₁ _).isLt hcol_zy

/-- 3-fold circular strengthening of Fox–Kleitman Lemma 6:
if `0 = v_p(a) = v_p(b) ≤ v_p(a + b) < C = v_p(c)` and `(M - 3) * v_p(a + b) ≤ (M - 6) * C`
with `M ≥ 6`, then `a x + b y + c z = 0` admits an `M`-colouring without monochromatic positive
solutions. -/
theorem avoidsThree_of_one_pos_vp {p M : ℕ} (hp : p.Prime) (hM : 6 ≤ M)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : 0 < vp p c)
    (hbound : (M - 3) * vp p (a + b) ≤ (M - 6) * vp p c) :
    AvoidsThree a b c M := by
  let : NeZero p := ⟨hp.ne_zero⟩
  exact avoidsThree_of_one_pos_vp_with_tags hp (by decide : 0 < 3) hM
    (fun _ _ hg => cayley_three_coloring hg) ha hb hc hab hva hvb hvc hbound

/-! ## Prime-by-prime valuation and product inequalities at `M = 12` -/

private lemma vp_sum_three_ge_of_one_pos {p : ℕ} (hp : p.Prime)
    {a b c : ℤ} (hab : a + b ≠ 0) (hc : c ≠ 0) (habc : a + b + c ≠ 0)
    (h3 : 3 * vp p (a + b) ≥ 2 * vp p c) :
    3 * vp p (a + b + c) ≥ 2 * vp p c := by
  have hmin := min_le_vp_add hp hab hc habc
  rcases le_total (vp p (a + b)) (vp p c) with hle | hge
  · rw [min_eq_left hle] at hmin; omega
  · rw [min_eq_right hge] at hmin; omega

private lemma prime_valuation_bounds_12 {a₁ a₂ a₃ : ℤ}
    (hNR : NonRadoThree a₁ a₂ a₃)
    (hgcd : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs = 1)
    (hno : ¬ AvoidsThree a₁ a₂ a₃ 12)
    {p : ℕ} (hp : p.Prime) :
    let e₁ := vp p a₁
    let e₂ := vp p a₂
    let e₃ := vp p a₃
    let s₁₂ := vp p (a₁ + a₂)
    let s₁₃ := vp p (a₁ + a₃)
    let s₂₃ := vp p (a₂ + a₃)
    let s₁₂₃ := vp p (a₁ + a₂ + a₃)
    (6 * e₁ + 6 * e₂ + 6 * e₃ ≤ 4 * s₁₂ + 4 * s₁₃ + 4 * s₂₃ + 5 * s₁₂₃) ∧
    (14 * e₁ + 14 * e₂ + 16 * e₃ ≤ 13 * s₁₂ + 10 * s₁₃ + 10 * s₂₃ + 11 * s₁₂₃) ∧
    (9 * e₁ + 12 * e₂ + 12 * e₃ ≤ 7 * s₁₂ + 7 * s₁₃ + 8 * s₂₃ + 11 * s₁₂₃) := by
  intro e₁ e₂ e₃ s₁₂ s₁₃ s₂₃ s₁₂₃
  have hmin0 : e₁ = 0 ∨ e₂ = 0 ∨ e₃ = 0 := by
    by_contra hall
    push Not at hall
    have hd1 : p ∣ a₁.natAbs := by
      have h1 : p ^ 1 ∣ a₁.natAbs :=
        (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hNR.h₁)).mpr
          (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hall.1))
      simpa using h1
    have hd2 : p ∣ a₂.natAbs := by
      have h2 : p ^ 1 ∣ a₂.natAbs :=
        (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hNR.h₂)).mpr
          (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hall.2.1))
      simpa using h2
    have hd3 : p ∣ a₃.natAbs := by
      have h3 : p ^ 1 ∣ a₃.natAbs :=
        (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hNR.h₃)).mpr
          (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hall.2.2))
      simpa using h3
    have hdg : p ∣ Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd hd1 hd2) hd3
    rw [hgcd] at hdg
    exact hp.not_dvd_one hdg
  have hnot_dist : ∀ {x y z : ℤ},
      (AvoidsThree x y z 4 → AvoidsThree a₁ a₂ a₃ 12) →
      x ≠ 0 → y ≠ 0 → z ≠ 0 → vp p x = 0 → 0 < vp p y → vp p y < vp p z → False := by
    intro x y z htr hx hy hz hvx hvy hvyz
    exact hno (htr (avoidsThree_of_distinct_vp hp hx hy hz hvx hvy hvyz))
  have htwo : ∀ {x y z : ℤ},
      (AvoidsThree x y z 12 → AvoidsThree a₁ a₂ a₃ 12) →
      x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y ≠ 0 →
      vp p z = 0 → 0 < vp p x → vp p x = vp p y → 3 * vp p x < vp p (x + y) := by
    intro x y z htr hx hy hz hxy hvz hdx hxy_eq
    by_contra hle
    exact hno (htr (avoidsThree_of_two_equal_vp hp (by omega) hx hy hz hxy hvz hdx hxy_eq (by omega)))
  have hone : ∀ {x y z : ℤ},
      (AvoidsThree x y z 12 → AvoidsThree a₁ a₂ a₃ 12) →
      x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y ≠ 0 →
      vp p x = 0 → vp p y = 0 → 0 < vp p z → 2 * vp p z < 3 * vp p (x + y) := by
    intro x y z htr hx hy hz hxy hvx hvy hvz
    by_contra hle
    exact hno (htr (avoidsThree_of_one_pos_vp hp (by omega) hx hy hz hxy hvx hvy hvz (by omega)))
  rcases hmin0 with h1 | h2 | h3
  · by_cases h2 : e₂ = 0
    · by_cases h3 : e₃ = 0
      · omega
      · have hb1 := hone id hNR.h₁ hNR.h₂ hNR.h₃ hNR.h₁₂ h1 h2 (Nat.pos_of_ne_zero h3)
        have hb2 := vp_sum_three_ge_of_one_pos hp hNR.h₁₂ hNR.h₃ hNR.h₁₂₃ (by omega)
        omega
    · by_cases h3 : e₃ = 0
      · have hb1 := hone avoidsThree_swap₂₃ hNR.h₁ hNR.h₃ hNR.h₂ hNR.h₁₃ h1 h3 (Nat.pos_of_ne_zero h2)
        have hsum_eq : a₁ + a₃ + a₂ = a₁ + a₂ + a₃ := by ring
        have hb2 := vp_sum_three_ge_of_one_pos hp hNR.h₁₃ hNR.h₂ (by rw [hsum_eq]; exact hNR.h₁₂₃) (by omega)
        rw [hsum_eq] at hb2
        omega
      · rcases lt_trichotomy e₂ e₃ with hlt | heq23 | hgt
        · exfalso; exact hnot_dist (avoidsThree_mono (by omega)) hNR.h₁ hNR.h₂ hNR.h₃ h1 (Nat.pos_of_ne_zero h2) hlt
        · have hb := htwo (fun h => avoidsThree_swap₁₃ (avoidsThree_swap₁₂ h))
            hNR.h₂ hNR.h₃ hNR.h₁ hNR.h₂₃ h1 (Nat.pos_of_ne_zero h2) heq23
          omega
        · exfalso; exact hnot_dist (fun h => avoidsThree_swap₂₃ (avoidsThree_mono (by omega) h))
            hNR.h₁ hNR.h₃ hNR.h₂ h1 (Nat.pos_of_ne_zero h3) hgt
  · by_cases h1 : e₁ = 0
    · by_cases h3 : e₃ = 0
      · omega
      · have hb1 := hone id hNR.h₁ hNR.h₂ hNR.h₃ hNR.h₁₂ h1 h2 (Nat.pos_of_ne_zero h3)
        have hb2 := vp_sum_three_ge_of_one_pos hp hNR.h₁₂ hNR.h₃ hNR.h₁₂₃ (by omega)
        omega
    · by_cases h3 : e₃ = 0
      · have hb1 := hone (fun h => avoidsThree_swap₁₃ (avoidsThree_swap₁₂ h))
          hNR.h₂ hNR.h₃ hNR.h₁ hNR.h₂₃ h2 h3 (Nat.pos_of_ne_zero h1)
        have hsum_eq : a₂ + a₃ + a₁ = a₁ + a₂ + a₃ := by ring
        have hb2 := vp_sum_three_ge_of_one_pos hp hNR.h₂₃ hNR.h₁ (by rw [hsum_eq]; exact hNR.h₁₂₃) (by omega)
        rw [hsum_eq] at hb2
        omega
      · rcases lt_trichotomy e₁ e₃ with hlt | heq13 | hgt
        · exfalso; exact hnot_dist (fun h => avoidsThree_swap₁₂ (avoidsThree_mono (by omega) h))
            hNR.h₂ hNR.h₁ hNR.h₃ h2 (Nat.pos_of_ne_zero h1) hlt
        · have hb := htwo avoidsThree_swap₂₃
            hNR.h₁ hNR.h₃ hNR.h₂ hNR.h₁₃ h2 (Nat.pos_of_ne_zero h1) heq13
          omega
        · exfalso; exact hnot_dist (fun h => avoidsThree_swap₁₂ (avoidsThree_swap₂₃ (avoidsThree_mono (by omega) h)))
            hNR.h₂ hNR.h₃ hNR.h₁ h2 (Nat.pos_of_ne_zero h3) hgt
  · by_cases h1 : e₁ = 0
    · by_cases h2 : e₂ = 0
      · omega
      · have hb1 := hone avoidsThree_swap₂₃ hNR.h₁ hNR.h₃ hNR.h₂ hNR.h₁₃ h1 h3 (Nat.pos_of_ne_zero h2)
        have hsum_eq : a₁ + a₃ + a₂ = a₁ + a₂ + a₃ := by ring
        have hb2 := vp_sum_three_ge_of_one_pos hp hNR.h₁₃ hNR.h₂ (by rw [hsum_eq]; exact hNR.h₁₂₃) (by omega)
        rw [hsum_eq] at hb2
        omega
    · by_cases h2 : e₂ = 0
      · have hb1 := hone (fun h => avoidsThree_swap₁₃ (avoidsThree_swap₁₂ h))
          hNR.h₂ hNR.h₃ hNR.h₁ hNR.h₂₃ h2 h3 (Nat.pos_of_ne_zero h1)
        have hsum_eq : a₂ + a₃ + a₁ = a₁ + a₂ + a₃ := by ring
        have hb2 := vp_sum_three_ge_of_one_pos hp hNR.h₂₃ hNR.h₁ (by rw [hsum_eq]; exact hNR.h₁₂₃) (by omega)
        rw [hsum_eq] at hb2
        omega
      · rcases lt_trichotomy e₁ e₂ with hlt | heq12 | hgt
        · exfalso; exact hnot_dist (fun h => avoidsThree_swap₁₃ (avoidsThree_swap₂₃ (avoidsThree_mono (by omega) h)))
            hNR.h₃ hNR.h₁ hNR.h₂ h3 (Nat.pos_of_ne_zero h1) hlt
        · have hb := htwo id hNR.h₁ hNR.h₂ hNR.h₃ hNR.h₁₂ h3 (Nat.pos_of_ne_zero h1) heq12
          omega
        · exfalso; exact hnot_dist (fun h => avoidsThree_swap₁₃ (avoidsThree_mono (by omega) h))
            hNR.h₃ hNR.h₂ hNR.h₁ h3 (Nat.pos_of_ne_zero h2) hgt

/-- Three exact integer product inequalities forced when a coprime non-Rado triple
`(a₁, a₂, a₃)` has no 12-colouring. -/
theorem three_inequalities_of_not_avoids_12 {a₁ a₂ a₃ : ℤ}
    (hNR : NonRadoThree a₁ a₂ a₃)
    (hgcd : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs = 1)
    (hno : ¬ AvoidsThree a₁ a₂ a₃ 12) :
    let A₁ := a₁.natAbs
    let A₂ := a₂.natAbs
    let A₃ := a₃.natAbs
    let S₁₂ := (a₁ + a₂).natAbs
    let S₁₃ := (a₁ + a₃).natAbs
    let S₂₃ := (a₂ + a₃).natAbs
    let S₁₂₃ := (a₁ + a₂ + a₃).natAbs
    (A₁ ^ 6 * A₂ ^ 6 * A₃ ^ 6 ≤ S₁₂ ^ 4 * S₁₃ ^ 4 * S₂₃ ^ 4 * S₁₂₃ ^ 5) ∧
    (A₁ ^ 14 * A₂ ^ 14 * A₃ ^ 16 ≤ S₁₂ ^ 13 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11) ∧
    (A₁ ^ 9 * A₂ ^ 12 * A₃ ^ 12 ≤ S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11) := by
  intro A₁ A₂ A₃ S₁₂ S₁₃ S₂₃ S₁₂₃
  have hA₁ : 0 < A₁ := Int.natAbs_pos.mpr hNR.h₁
  have hA₂ : 0 < A₂ := Int.natAbs_pos.mpr hNR.h₂
  have hA₃ : 0 < A₃ := Int.natAbs_pos.mpr hNR.h₃
  have hS₁₂ : 0 < S₁₂ := Int.natAbs_pos.mpr hNR.h₁₂
  have hS₁₃ : 0 < S₁₃ := Int.natAbs_pos.mpr hNR.h₁₃
  have hS₂₃ : 0 < S₂₃ := Int.natAbs_pos.mpr hNR.h₂₃
  have hS₁₂₃ : 0 < S₁₂₃ := Int.natAbs_pos.mpr hNR.h₁₂₃
  have hle_of_fac : ∀ {X Y : ℕ}, 0 < X → 0 < Y →
      (∀ p : ℕ, p.Prime → X.factorization p ≤ Y.factorization p) → X ≤ Y := by
    intro X Y hX hY hfac
    have hdvd : X ∣ Y := (Nat.factorization_le_iff_dvd hX.ne' hY.ne').mp (by
      intro p
      by_cases hp : p.Prime
      · exact hfac p hp
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp])
    exact Nat.le_of_dvd hY hdvd
  refine ⟨?_, ?_, ?_⟩
  · apply hle_of_fac (by positivity) (by positivity)
    intro p hp
    have hb := (prime_valuation_bounds_12 hNR hgcd hno hp).1
    have hL : (A₁ ^ 6 * A₂ ^ 6 * A₃ ^ 6).factorization p =
        6 * A₁.factorization p + 6 * A₂.factorization p + 6 * A₃.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
      simp
    have hR : (S₁₂ ^ 4 * S₁₃ ^ 4 * S₂₃ ^ 4 * S₁₂₃ ^ 5).factorization p =
        4 * S₁₂.factorization p + 4 * S₁₃.factorization p +
        4 * S₂₃.factorization p + 5 * S₁₂₃.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
      simp
    rw [hL, hR]
    simpa [vp, A₁, A₂, A₃, S₁₂, S₁₃, S₂₃, S₁₂₃] using hb
  · apply hle_of_fac (by positivity) (by positivity)
    intro p hp
    have hb := (prime_valuation_bounds_12 hNR hgcd hno hp).2.1
    have hL : (A₁ ^ 14 * A₂ ^ 14 * A₃ ^ 16).factorization p =
        14 * A₁.factorization p + 14 * A₂.factorization p + 16 * A₃.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
      simp
    have hR : (S₁₂ ^ 13 * S₁₃ ^ 10 * S₂₃ ^ 10 * S₁₂₃ ^ 11).factorization p =
        13 * S₁₂.factorization p + 10 * S₁₃.factorization p +
        10 * S₂₃.factorization p + 11 * S₁₂₃.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
      simp
    rw [hL, hR]
    simpa [vp, A₁, A₂, A₃, S₁₂, S₁₃, S₂₃, S₁₂₃] using hb
  · apply hle_of_fac (by positivity) (by positivity)
    intro p hp
    have hb := (prime_valuation_bounds_12 hNR hgcd hno hp).2.2
    have hL : (A₁ ^ 9 * A₂ ^ 12 * A₃ ^ 12).factorization p =
        9 * A₁.factorization p + 12 * A₂.factorization p + 12 * A₃.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
      simp
    have hR : (S₁₂ ^ 7 * S₁₃ ^ 7 * S₂₃ ^ 8 * S₁₂₃ ^ 11).factorization p =
        7 * S₁₂.factorization p + 7 * S₁₃.factorization p +
        8 * S₂₃.factorization p + 11 * S₁₂₃.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
      simp
    rw [hL, hR]
    simpa [vp, A₁, A₂, A₃, S₁₂, S₁₃, S₂₃, S₁₂₃] using hb

end TruthMines.RadoBoundedness
