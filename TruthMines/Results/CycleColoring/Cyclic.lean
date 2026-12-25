module

public import TruthMines.Results.CycleColoring.Gap

/-!
# Euler logarithmic derivatives and cyclic traces

For a formal series `U` with constant term `1`, `elog U = U⁻¹ * euler U`
satisfies the cyclic trace product rule `cyc (elog (U * V)) = cyc (elog U) + cyc (elog V)`
and links the cyclic series `cyclicSeries` to the interval weights `C` upon
summing over one unspecified site.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleColoring

open Series

namespace Series

variable {α β : Type}

/-- Euler degree derivation multiplying each word `w` by `w.length`. -/
def euler : Series α →ₗ[ℝ] Series α where
  toFun f := make fun w => (w.length : ℝ) * cf f w
  map_add' f g := by ext w; simp [mul_add]
  map_smul' c f := by ext w; simp [mul_left_comm]

@[simp] theorem cf_euler (f : Series α) (w : List α) :
    cf (euler f) w = (w.length : ℝ) * cf f w := rfl

@[simp] theorem euler_one : euler (1 : Series α) = 0 := by
  ext w; cases w <;> simp

theorem euler_mul (f g : Series α) :
    euler (f * g) = euler f * g + f * euler g := by
  ext w
  simp only [cf_euler, cf_add, cf_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlen : w.length = (w.take i).length + (w.drop i).length := by
    rw [← List.length_append, List.take_append_drop]
  have hcast : (w.length : ℝ) = ((w.take i).length : ℝ) + ((w.drop i).length : ℝ) := by
    exact_mod_cast hlen
  rw [hcast]
  ring

theorem subst_euler (S : β → Finset α) (f : Series α) :
    subst S (euler f) = euler (subst S f) := by
  ext w
  exact read_degrees S (fun n => (n : ℝ)) w f

/-- Formal logarithmic derivative `U⁻¹ * euler U` for constant-one series. -/
def elog (u : Series α) : Series α := u⁻¹ * euler u

@[simp] theorem elog_one : elog (1 : Series α) = 0 := by
  simp [elog]

theorem subst_elog (S : β → Finset α) {u : Series α} (hu : cf u [] = 1) :
    subst S (elog u) = elog (subst S u) := by
  rw [elog, map_mul, subst_inv S hu, subst_euler, elog]

/-- Cyclic word rotation by `k` steps. -/
def rot : ℕ → List α → List α
  | 0, w => w
  | _ + 1, [] => []
  | k + 1, i :: w => rot k (w ++ [i])

@[simp] theorem rot_zero (w : List α) : rot 0 w = w := rfl

@[simp] theorem rot_nil (k : ℕ) : rot k ([] : List α) = [] := by
  cases k <;> rfl

theorem rot_cons_succ (k : ℕ) (i : α) (w : List α) :
    rot (k + 1) (i :: w) = rot k (w ++ [i]) := rfl

@[simp] theorem length_rot (k : ℕ) (w : List α) : (rot k w).length = w.length := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons i w => simp [rot_cons_succ, ih]

theorem rot_add (a b : ℕ) (w : List α) : rot (a + b) w = rot a (rot b w) := by
  induction b generalizing w with
  | zero => simp
  | succ b ih =>
    cases w with
    | nil => simp
    | cons i w =>
      rw [Nat.add_succ, rot_cons_succ, rot_cons_succ, ih]

theorem rot_append_length (u v : List α) : rot u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp
  | cons i u ih =>
    simp only [List.length_cons, List.cons_append, rot_cons_succ]
    simpa [List.append_assoc] using ih (v ++ [i])

@[simp] theorem rot_length (w : List α) : rot w.length w = w := by
  simpa using rot_append_length w []

theorem rot_mod (k : ℕ) (w : List α) : rot (k % w.length) w = rot k w := by
  by_cases hw : w = []
  · subst hw; simp
  · conv_rhs => rw [← Nat.div_add_mod k w.length]
    generalize k / w.length = q, k % w.length = r
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : w.length * (q + 1) + r = (w.length * q + r) + w.length := by ring
      rw [heq, rot_add, rot_length, ih]

theorem rot_map {γ : Type} (g : α → γ) (k : ℕ) (w : List α) :
    rot k (w.map g) = (rot k w).map g := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons i w =>
      rw [List.map_cons, rot_cons_succ, rot_cons_succ, ← ih, List.map_append,
        List.map_cons, List.map_nil]

theorem rot_succ_cons_eq {k : ℕ} (c : α) {u : List α} (hk : k ≤ u.length) :
    rot (k + 1) (c :: u) = u.drop k ++ c :: u.take k := by
  have hlen : (c :: u.take k).length = k + 1 := by
    simp [Nat.min_eq_left hk]
  have happ : (c :: u.take k) ++ u.drop k = c :: u := by
    simp [List.take_append_drop]
  calc rot (k + 1) (c :: u)
      = rot (c :: u.take k).length ((c :: u.take k) ++ u.drop k) := by rw [hlen, happ]
    _ = u.drop k ++ (c :: u.take k) := rot_append_length _ _

/-- Sum of coefficients of `f` over all `w.length` cyclic rotations of `w`. -/
def cyc (f : Series α) (w : List α) : ℝ :=
  ∑ k ∈ Finset.range w.length, cf f (rot k w)

@[simp] theorem cyc_nil (f : Series α) : cyc f [] = 0 := by
  simp [cyc]

@[simp] theorem cyc_zero (w : List α) : cyc (0 : Series α) w = 0 := by
  simp [cyc]

theorem cyc_add (f g : Series α) (w : List α) :
    cyc (f + g) w = cyc f w + cyc g w := by
  simp [cyc, Finset.sum_add_distrib]

theorem cyc_sub (f g : Series α) (w : List α) :
    cyc (f - g) w = cyc f w - cyc g w := by
  simp [cyc, Finset.sum_sub_distrib]

theorem cyc_neg (f : Series α) (w : List α) :
    cyc (-f) w = - cyc f w := by
  simp [cyc]

theorem cyc_smul (c : ℝ) (f : Series α) (w : List α) :
    cyc (c • f) w = c * cyc f w := by
  simp [cyc, Finset.mul_sum]

theorem cyc_sum {ι : Type} (s : Finset ι) (f : ι → Series α) (w : List α) :
    cyc (∑ i ∈ s, f i) w = ∑ i ∈ s, cyc (f i) w := by
  unfold cyc
  simp only [cf_sum]
  exact Finset.sum_comm

theorem cyc_rotate_one (f : Series α) (i : α) (w : List α) :
    cyc f (i :: w) = cyc f (w ++ [i]) := by
  unfold cyc
  have hlen : (w ++ [i]).length = w.length + 1 := by simp
  rw [List.length_cons, hlen, Finset.sum_range_succ', Finset.sum_range_succ]
  have hlast : rot w.length (w ++ [i]) = i :: w := rot_append_length w [i]
  simp only [rot_zero, rot_cons_succ, hlast, add_comm]

theorem cyc_relabel (e : Equiv.Perm α) (f : Series α) (w : List α) :
    cyc (relabel e f) w = cyc f (w.map e) := by
  unfold cyc
  simp only [List.length_map, relabel_cf]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rot_map]

/-- Cyclic trace vanishes on commutators: `cyc (f * g) w = cyc (g * f) w` for all `f, g, w`. -/
theorem cyc_mul_comm (f g : Series α) (w : List α) :
    cyc (f * g) w = cyc (g * f) w := by
  by_cases hw : w = []
  · subst hw; simp
  set n : ℕ := w.length
  have hn : 0 < n := List.length_pos_iff.mpr hw
  have expand_side (a b : Series α) :
      cyc (a * b) w =
        cf a [] * cyc b w + cyc a w * cf b [] +
        ∑ p ∈ Finset.range n ×ˢ Finset.Ico 1 n,
          cf a ((rot p.1 w).take p.2) * cf b ((rot p.1 w).drop p.2) := by
    unfold cyc
    change (∑ k ∈ Finset.range n, cf (a * b) (rot k w)) = _
    have hsplit (k : ℕ) :
        cf (a * b) (rot k w) =
          (cf a [] * cf b (rot k w) + cf a (rot k w) * cf b []) +
          ∑ j ∈ Finset.Ico 1 n, cf a ((rot k w).take j) * cf b ((rot k w).drop j) := by
      rw [cf_mul, length_rot]
      change (∑ j ∈ Finset.range (n + 1), _) = _
      rw [Finset.sum_range_succ, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_le_of_lt hn),
        Nat.Ico_succ_singleton]
      have ht : (rot k w).take n = rot k w := List.take_of_length_le (length_rot k w).le
      have hd : (rot k w).drop n = [] := List.drop_eq_nil_of_le (length_rot k w).le
      simp only [Finset.sum_singleton, List.take_zero, List.drop_zero, ht, hd]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_product]
  rw [expand_side f g, expand_side g f]
  have hends : cf f [] * cyc g w + cyc f w * cf g [] =
      cf g [] * cyc f w + cyc g w * cf f [] := by ring
  rw [hends]
  congr 1
  refine Finset.sum_bij (fun p _ => ((p.1 + p.2) % n, n - p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp ⊢
    exact ⟨Nat.mod_lt _ hn, by omega, by omega⟩
  · rintro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico, Prod.mk.injEq] at hp₁ hp₂ heq
    have hj : j₁ = j₂ := by omega
    subst hj
    have hk : k₁ = k₂ := by
      have h1 : ((k₁ + j₁) % n + (n - j₁)) % n = k₁ := by
        rw [Nat.mod_add_mod, show k₁ + j₁ + (n - j₁) = k₁ + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp₁.1]
      have h2 : ((k₂ + j₁) % n + (n - j₁)) % n = k₂ := by
        rw [Nat.mod_add_mod, show k₂ + j₁ + (n - j₁) = k₂ + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp₂.1]
      rw [← h1, heq.1, h2]
    exact Prod.ext hk rfl
  · rintro ⟨k', j'⟩ hp'
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp'
    refine ⟨((k' + j') % n, n - j'), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      exact ⟨Nat.mod_lt _ hn, by omega, by omega⟩
    · ext
      · dsimp
        rw [Nat.mod_add_mod, show k' + j' + (n - j') = k' + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hp'.1]
      · dsimp; omega
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp
    set v := rot k w
    have hvlen : v.length = n := length_rot k w
    set u₁ := v.take j
    set u₂ := v.drop j
    have hu₁ : u₁.length = j := by simp [u₁, hvlen, Nat.min_eq_left hp.2.2.le]
    have hu₂ : u₂.length = n - j := by simp [u₂, hvlen]
    have happ : u₁ ++ u₂ = v := List.take_append_drop j v
    have hrot : rot ((k + j) % n) w = u₂ ++ u₁ := by
      calc rot ((k + j) % n) w
          = rot (k + j) w := by rw [← rot_mod (k + j) w]
        _ = rot j v := by rw [add_comm k j, rot_add]
        _ = rot u₁.length (u₁ ++ u₂) := by rw [hu₁, happ]
        _ = u₂ ++ u₁ := rot_append_length u₁ u₂
    have htake : (u₂ ++ u₁).take (n - j) = u₂ := by
      rw [← hu₂, List.take_left]
    have hdrop : (u₂ ++ u₁).drop (n - j) = u₁ := by
      rw [← hu₂, List.drop_left]
    dsimp
    rw [hrot, htake, hdrop]
    exact mul_comm _ _

theorem cyc_elog_mul {u v : Series α} (hu : cf u [] = 1) (hv : cf v [] = 1) (w : List α) :
    cyc (elog (u * v)) w = cyc (elog u) w + cyc (elog v) w := by
  have hexp : elog (u * v) = v⁻¹ * (elog u * v) + elog v := by
    rw [elog, inv_prod hu hv, euler_mul, mul_add]
    simp only [elog, mul_assoc]
    rw [inv_mul_cancel hu]
  rw [hexp, cyc_add, cyc_mul_comm v⁻¹ (elog u * v), mul_assoc, mul_inv hv, mul_one]

theorem cyc_elog_inv {u : Series α} (hu : cf u [] = 1) (w : List α) :
    cyc (elog u⁻¹) w = - cyc (elog u) w := by
  have h1 : cyc (elog (u * u⁻¹)) w = 0 := by
    rw [mul_inv hu, elog_one, cyc_zero]
  rw [cyc_elog_mul hu (cf_inv_nil hu)] at h1
  linarith

/-- Word-reversal anti-automorphism on formal series. -/
def rev : Series α →ₗ[ℝ] Series α where
  toFun f := make fun w => cf f w.reverse
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem cf_rev (f : Series α) (w : List α) : cf (rev f) w = cf f w.reverse := rfl

@[simp] theorem rev_one : rev (1 : Series α) = 1 := by
  ext w; simp [List.reverse_eq_nil_iff]

theorem rev_mul (f g : Series α) : rev (f * g) = rev g * rev f := by
  ext w
  simp only [cf_rev, cf_mul, List.length_reverse]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hsub : w.length - (w.length + 1 - 1 - j) = j := by
    have := Finset.mem_range.mp hj
    omega
  rw [List.take_reverse, List.drop_reverse, hsub, mul_comm]

theorem rev_scale (t : ℝ) (f : Series α) : rev (scale t f) = scale t (rev f) := by
  ext w; simp

theorem rev_inv {u : Series α} (hu : cf u [] = 1) : rev u⁻¹ = (rev u)⁻¹ := by
  symm
  apply inv_eq (by simp [hu])
  rw [← rev_mul, inv_mul hu, rev_one]

theorem rev_letter (i : α) : rev (letter i) = letter i := by
  classical
  ext w
  simp only [cf_rev, cf_letter]
  by_cases h : w = [i]
  · subst h; simp
  · have hr : w.reverse ≠ [i] := by
      intro heq
      apply h
      simpa using List.reverse_eq_iff.mp heq
    simp [h, hr]

theorem rev_euler (f : Series α) : rev (euler f) = euler (rev f) := by
  ext w; simp

theorem cyc_rev (f : Series α) (w : List α) : cyc (rev f) w = cyc f w.reverse := by
  by_cases hw : w = []
  · subst hw; simp
  set n : ℕ := w.length
  have hn : 0 < n := List.length_pos_iff.mpr hw
  unfold cyc
  rw [List.length_reverse]
  change (∑ k ∈ Finset.range n, cf f (rot k w).reverse) =
    ∑ j ∈ Finset.range n, cf f (rot j w.reverse)
  refine Finset.sum_bij (fun k _ => (n - k) % n) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := Finset.mem_range.mp hk₁
    have h2 := Finset.mem_range.mp hk₂
    rcases eq_or_ne k₁ 0 with rfl | hk₁0
    · simp only [Nat.sub_zero, Nat.mod_self] at heq
      rcases eq_or_ne k₂ 0 with rfl | hk₂0
      · rfl
      · have : (n - k₂) % n = n - k₂ := Nat.mod_eq_of_lt (by omega)
        omega
    · have hm1 : (n - k₁) % n = n - k₁ := Nat.mod_eq_of_lt (by omega)
      rcases eq_or_ne k₂ 0 with rfl | hk₂0
      · simp only [Nat.sub_zero, Nat.mod_self] at heq
        omega
      · have hm2 : (n - k₂) % n = n - k₂ := Nat.mod_eq_of_lt (by omega)
        omega
  · intro j hj
    have hjl := Finset.mem_range.mp hj
    refine ⟨(n - j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · have hm : (n - j) % n = n - j := Nat.mod_eq_of_lt (by omega)
      rw [hm, show n - (n - j) = j by omega, Nat.mod_eq_of_lt hjl]
  · intro k hk
    have hkl : k ≤ w.length := (Finset.mem_range.mp hk).le
    set u := w.take k
    set v := w.drop k
    have hu : u.length = k := by simp [u, Nat.min_eq_left hkl]
    have hv : v.reverse.length = n - k := by simp [v, n]
    have hw_eq : u ++ v = w := List.take_append_drop k w
    have hrot_k : rot k w = v ++ u := by
      rw [← hu, ← hw_eq]
      exact rot_append_length u v
    have hw_rev : w.reverse = v.reverse ++ u.reverse := by
      rw [← hw_eq, List.reverse_append]
    calc cf f (rot k w).reverse
        = cf f (u.reverse ++ v.reverse) := by rw [hrot_k, List.reverse_append]
      _ = cf f (rot (n - k) w.reverse) := by
            rw [hw_rev, ← hv, rot_append_length]
      _ = cf f (rot ((n - k) % n) w.reverse) := by
            have hmod : rot ((n - k) % w.reverse.length) w.reverse = rot (n - k) w.reverse :=
              rot_mod (n - k) w.reverse
            simpa [List.length_reverse, n] using congrArg (cf f) hmod.symm

theorem cyc_rev_elog {u : Series α} (hu : cf u [] = 1) (w : List α) :
    cyc (rev (elog u)) w = cyc (elog (rev u)) w := by
  rw [elog, rev_mul, rev_euler, rev_inv hu, cyc_mul_comm, elog]

end Series

namespace Tuning

variable {q : ℕ} (p : Tuning q)

/-- Cyclic Euler-log generating series `F` whose rotations produce the cycle probabilities. -/
def cyclicSeries (c : Series (Fin q)) : Series (Fin q) :=
  elog (scale p.t⁻¹ (p.D c)) - elog (scale p.t (p.D c)) -
    ∑ i : Fin q, (elog (1 + letter i * c) - elog (1 + letter i * p.shift c))

/-- Normalization multiplier `n (1 - t^n) (t^{-n} + 2 + t^n - q)` in cycle length `n`. -/
def mult (n : ℕ) : ℝ :=
  (n : ℝ) * (1 - p.t ^ n) * (p.t⁻¹ ^ n + 2 + p.t ^ n - (q : ℝ))

theorem mult_pos (hcard : (q : ℝ) * p.t = (1 + p.t) ^ 2) {n : ℕ} (hn : 2 ≤ n) :
    0 < p.mult n := by
  have ht_pos : 0 < p.t := p.pos
  have ht_ne : p.t ≠ 0 := p.tn
  have hq_eq : (q : ℝ) = p.t⁻¹ + 2 + p.t := by
    field_simp [ht_ne]
    linarith [hcard]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hfac : p.t⁻¹ ^ (m + 2) + 2 + p.t ^ (m + 2) - (q : ℝ) =
      p.t⁻¹ ^ (m + 2) * (1 - p.t ^ (m + 1)) * (1 - p.t ^ (m + 3)) := by
    rw [hq_eq, inv_pow]
    have htp : p.t ^ (m + 2) ≠ 0 := pow_ne_zero _ ht_ne
    field_simp [ht_ne, htp]
    ring
  unfold mult
  rw [hfac]
  have h1 : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
  have h2 : 0 < 1 - p.t ^ (m + 2) := sub_pos.mpr (p.pow_lt (by omega))
  have h3 : 0 < p.t⁻¹ ^ (m + 2) := by positivity
  have h4 : 0 < 1 - p.t ^ (m + 1) := sub_pos.mpr (p.pow_lt (by omega))
  have h5 : 0 < 1 - p.t ^ (m + 3) := sub_pos.mpr (p.pow_lt (by omega))
  positivity

theorem relabel_cyclicSeries {C : Series (Fin q)} (hc : p.Solves letter C)
    (e : Equiv.Perm (Fin q)) :
    relabel e (p.cyclicSeries C) = p.cyclicSeries C := by
  have hC : relabel e C = C := p.symmetric hc e
  have hD : relabel e (p.D C) = p.D C := by
    simp only [D, shift, relabel, map_sub, subst_smul, subst_scale]
    change p.s⁻¹ • (relabel e C - p.t • scale p.t (relabel e C)) = _
    rw [hC]
  have hS : relabel e (p.shift C) = p.shift C := by
    simp only [shift, relabel, subst_smul, subst_scale]
    change p.t • scale p.t (relabel e C) = _
    rw [hC]
  have h1 : cf (scale p.t⁻¹ (p.D C)) [] = 1 := by simp [p.D_nil hc.one]
  have h2 : cf (scale p.t (p.D C)) [] = 1 := by simp [p.D_nil hc.one]
  have h3 (i : Fin q) : cf (1 + letter i * C) [] = 1 := by simp
  have h4 (i : Fin q) : cf (1 + letter i * p.shift C) [] = 1 := by simp
  unfold cyclicSeries
  simp only [relabel, map_sub, map_sum]
  rw [subst_elog _ h1, subst_elog _ h2, subst_scale, subst_scale]
  change elog (scale p.t⁻¹ (relabel e (p.D C))) - elog (scale p.t (relabel e (p.D C))) -
    ∑ i, (subst (fun j => {e j}) (elog (1 + letter i * C)) -
          subst (fun j => {e j}) (elog (1 + letter i * p.shift C))) = _
  rw [hD]
  congr 1
  have hsum : (∑ i : Fin q,
      (subst (fun j => {e j}) (elog (1 + letter i * C)) -
       subst (fun j => {e j}) (elog (1 + letter i * p.shift C)))) =
      ∑ i : Fin q, (elog (1 + letter (e.symm i) * C) -
        elog (1 + letter (e.symm i) * p.shift C)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subst_elog _ (h3 i), subst_elog _ (h4 i), map_add, map_add, map_one,
      map_mul, map_mul]
    change elog (1 + relabel e (letter i) * relabel e C) -
      elog (1 + relabel e (letter i) * relabel e (p.shift C)) = _
    rw [relabel_letter, hC, hS]
  rw [hsum, Equiv.sum_comp e.symm (fun i =>
    elog (1 + letter i * C) - elog (1 + letter i * p.shift C))]

section HoleExtraction

private theorem embed_smul (c : ℝ) (f : Series (Fin q)) :
    embed (c • f) = c • embed f := subst_smul _ c f

private theorem expand_smul (c : ℝ) (f : Series (Fin q)) :
    expand (c • f) = c • expand f := subst_smul _ c f

private theorem embed_scale (t : ℝ) (f : Series (Fin q)) :
    embed (scale t f) = scale t (embed f) := subst_scale _ t f

private theorem expand_scale (t : ℝ) (f : Series (Fin q)) :
    expand (scale t f) = scale t (expand f) := subst_scale _ t f

private theorem embed_elog {u : Series (Fin q)} (hu : cf u [] = 1) :
    embed (elog u) = elog (embed u) := subst_elog _ hu

private theorem expand_elog {u : Series (Fin q)} (hu : cf u [] = 1) :
    expand (elog u) = elog (expand u) := subst_elog _ hu

private theorem cyc_embed_none (f : Series (Fin q)) (u : List (Fin q)) :
    cyc (embed f) (none :: u.map some) = 0 := by
  unfold cyc
  simp only [List.length_cons, List.length_map]
  rw [Finset.sum_range_succ']
  have h0 : cf (embed f) (rot 0 (none :: u.map some)) = 0 := by
    simpa using embed_none f [] (u.map some)
  rw [h0, add_zero]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hle : k ≤ u.length := Nat.le_of_lt (Finset.mem_range.mp hk)
  have hrot : rot (k + 1) (none :: u.map some) =
      (u.drop k).map some ++ none :: (u.take k).map some := by
    rw [rot_succ_cons_eq none (by simpa using hle), ← List.map_drop, ← List.map_take]
  rw [hrot]
  exact embed_none f (u.drop k) ((u.take k).map some)

private theorem cyc_expand_none (F : Series (Fin q)) (u : List (Fin q)) :
    cyc (expand F) (none :: u.map some) = ∑ i : Fin q, cyc F (i :: u) := by
  unfold cyc
  simp only [List.length_cons, List.length_map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases k with _ | k
  · simpa using expand_one F [] u
  · have hle : k ≤ u.length := by
      have := Finset.mem_range.mp hk
      omega
    have hnone : rot (k + 1) (none :: u.map some) =
        (u.drop k).map some ++ none :: (u.take k).map some := by
      rw [rot_succ_cons_eq none (by simpa using hle), ← List.map_drop, ← List.map_take]
    rw [hnone, expand_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rot_succ_cons_eq i hle]

private theorem cyc_elog_br_comm {α : Type} (a y : Series α) (hy : cf y [] = 0)
    (w : List α) :
    cyc (elog (br a y)) w = cyc (elog (br y a)) w := by
  have h1 : y * (br a y)⁻¹ = (br y a)⁻¹ * y := by
    calc y * (br a y)⁻¹
        = (br y a)⁻¹ * (br y a * (y * (br a y)⁻¹)) := by
            rw [inv_mul_cancel (br_nil' hy a)]
      _ = (br y a)⁻¹ * ((br y a * y) * (br a y)⁻¹) := by rw [mul_assoc]
      _ = (br y a)⁻¹ * ((y * br a y) * (br a y)⁻¹) := by rw [br_comm]
      _ = (br y a)⁻¹ * y := by rw [mul_assoc, mul_inv (br_nil hy a), mul_one]
  have h2 : (br a y)⁻¹ * a = a * (br y a)⁻¹ := by
    have hba : a * br y a = br a y * a := by unfold br; noncomm_ring
    calc (br a y)⁻¹ * a
        = (br a y)⁻¹ * (a * (br y a * (br y a)⁻¹)) := by
            rw [mul_inv (br_nil' hy a), mul_one]
      _ = (br a y)⁻¹ * ((a * br y a) * (br y a)⁻¹) := by rw [mul_assoc a]
      _ = (br a y)⁻¹ * ((br a y * a) * (br y a)⁻¹) := by rw [hba]
      _ = a * (br y a)⁻¹ := by rw [mul_assoc (br a y), inv_mul_cancel (br_nil hy a)]
  have he1 : euler (br a y) = - (euler a * y + a * euler y) := by
    unfold br
    rw [map_sub, euler_one, zero_sub, euler_mul]
  have he2 : euler (br y a) = - (euler y * a + y * euler a) := by
    unfold br
    rw [map_sub, euler_one, zero_sub, euler_mul]
  rw [elog, elog, he1, he2, mul_neg, mul_neg, cyc_neg, cyc_neg, mul_add, mul_add,
    cyc_add, cyc_add]
  have ht1 : cyc ((br a y)⁻¹ * (euler a * y)) w = cyc ((br y a)⁻¹ * (y * euler a)) w := by
    rw [← mul_assoc, cyc_mul_comm _ y, ← mul_assoc, h1, mul_assoc]
  have ht2 : cyc ((br a y)⁻¹ * (a * euler y)) w = cyc ((br y a)⁻¹ * (euler y * a)) w := by
    rw [← mul_assoc, h2, mul_assoc, cyc_mul_comm a, mul_assoc]
  rw [ht1, ht2]
  ring

private theorem cf_letter_none_mul_map_some (h : Series (Option (Fin q))) (v : List (Fin q)) :
    cf (letter (none : Option (Fin q)) * h) (v.map some) = 0 := by
  classical
  cases v with
  | nil => simp
  | cons c v => simp [cf_letter_mul]

private theorem cyc_elog_br_left (f : Series (Fin q)) (u : List (Fin q)) :
    cyc (elog (br (letter (none : Option (Fin q))) (embed f))) (none :: u.map some) =
      - (((u.length + 1 : ℕ) : ℝ) * cf f u) := by
  classical
  set y : Series (Option (Fin q)) := letter none
  set A : Series (Option (Fin q)) := embed f
  have hy0 : cf y [] = 0 := letter_nil none
  have hey : euler y = y := by
    ext w
    simp only [y, cf_euler, cf_letter]
    split_ifs with h
    · subst h; simp
    · simp
  have he_yA : euler (y * A) = y * (A + euler A) := by
    rw [euler_mul, hey, mul_add]
  have hy_comm : (br y A)⁻¹ * y = y * (br A y)⁻¹ := by
    calc (br y A)⁻¹ * y
        = ((br y A)⁻¹ * (y * br A y)) * (br A y)⁻¹ := by
            rw [mul_assoc (br y A)⁻¹, mul_assoc y, mul_inv (br_nil hy0 A), mul_one]
      _ = ((br y A)⁻¹ * (br y A * y)) * (br A y)⁻¹ := by rw [br_comm]
      _ = y * (br A y)⁻¹ := by rw [inv_mul_cancel (br_nil' hy0 A)]
  have hbr_inv : (br A y)⁻¹ = 1 + A * y * (br A y)⁻¹ := by
    have e : br A y * (br A y)⁻¹ = 1 := mul_inv (br_nil hy0 A)
    rw [br, sub_mul, one_mul] at e
    exact sub_eq_iff_eq_add.mp e
  set H : Series (Option (Fin q)) := (br A y)⁻¹ * (A + euler A)
  have helog_eq : elog (br y A) = - euler (y * A) - y * (A * (y * H)) := by
    have hstep : (br y A)⁻¹ * euler (y * A) = euler (y * A) + y * (A * (y * H)) := by
      calc (br y A)⁻¹ * euler (y * A)
          = ((br y A)⁻¹ * y) * (A + euler A) := by rw [he_yA, mul_assoc]
        _ = y * ((br A y)⁻¹ * (A + euler A)) := by rw [hy_comm, mul_assoc]
        _ = y * ((1 + A * y * (br A y)⁻¹) * (A + euler A)) := by
            conv_lhs => rw [hbr_inv]
        _ = y * (A + euler A) + y * (A * (y * H)) := by
            rw [add_mul, one_mul, mul_add]
            simp only [H, mul_assoc]
        _ = euler (y * A) + y * (A * (y * H)) := by rw [← he_yA]
    have he_br : euler (br y A) = - euler (y * A) := by
      unfold br
      rw [map_sub, euler_one, zero_sub]
    rw [elog, he_br, mul_neg, hstep]
    abel
  have hkill_none (v : List (Fin q)) :
      cf (y * (A * (y * H))) (none :: v.map some) = 0 := by
    simp only [y, cf_letter_mul, ↓reduceIte]
    rw [cf_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← List.map_drop, cf_letter_none_mul_map_some H (v.drop j), mul_zero]
  have hkill_rot (k : ℕ) (hk : k < u.length + 1) :
      cf (y * (A * (y * H))) (rot k (none :: u.map some)) = 0 := by
    rcases k with _ | k
    · exact hkill_none u
    · have hlt : k < u.length := by omega
      have hrot : rot (k + 1) (none :: u.map some) =
          (u.drop k).map some ++ none :: (u.take k).map some := by
        rw [rot_succ_cons_eq none (by simpa using hlt.le), ← List.map_drop, ← List.map_take]
      rw [hrot]
      cases hdk : u.drop k with
      | nil =>
        have : (u.drop k).length = 0 := by rw [hdk]; rfl
        simp at this; omega
      | cons c rest =>
        simp [y, cf_letter_mul]
  rw [helog_eq, cyc_sub, cyc_neg]
  have hzero2 : cyc (y * (A * (y * H))) (none :: u.map some) = 0 := by
    unfold cyc
    simp only [List.length_cons, List.length_map]
    exact Finset.sum_eq_zero fun k hk => hkill_rot k (Finset.mem_range.mp hk)
  rw [hzero2, sub_zero]
  unfold cyc
  simp only [List.length_cons, List.length_map]
  rw [Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range u.length,
      cf (euler (y * A)) (rot (k + 1) (none :: u.map some)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k < u.length := Finset.mem_range.mp hk
    have hrot : rot (k + 1) (none :: u.map some) =
        (u.drop k).map some ++ none :: (u.take k).map some := by
      rw [rot_succ_cons_eq none (by simpa using hlt.le), ← List.map_drop, ← List.map_take]
    rw [hrot, cf_euler]
    cases hdk : u.drop k with
    | nil =>
      have : (u.drop k).length = 0 := by rw [hdk]; rfl
      simp at this; omega
    | cons c rest =>
      simp [y, cf_letter_mul]
  rw [htail, zero_add, rot_zero, cf_euler]
  simp only [List.length_cons, List.length_map, y, A, cf_letter_mul, ↓reduceIte]
  rw [embed, subst_map]

theorem cyc_expand_cyclicSeries_trans {C : Series (Fin q)} (hC_one : cf C [] = 1)
    {C₀ : Series (Option (Fin q))} (hC₀_one : cf C₀ [] = 1)
    (hexpC : expand C = trans (letter none) C₀)
    (W : List (Option (Fin q))) :
    cyc (expand (p.cyclicSeries C)) W =
      (cyc (elog (scale p.t⁻¹ (p.D C₀))) W -
       cyc (elog (scale p.t (p.D C₀))) W -
       ∑ i : Fin q,
         (cyc (elog (1 + letter (some i) * C₀)) W -
          cyc (elog (1 + letter (some i) * p.shift C₀)) W)) +
      (- cyc (elog (br (letter none) (p.back C₀))) W +
       ((q : ℝ) - 1) * cyc (elog (br (letter none) C₀)) W -
       ((q : ℝ) - 1) * cyc (elog (br (letter none) (p.shift C₀))) W +
       cyc (elog (br (letter none) (p.shift (p.shift C₀)))) W) := by
  set y : Series (Option (Fin q)) := letter none
  have hy0 : cf y [] = 0 := letter_nil none
  have hyt : scale p.t y = p.t • y := scale_letter p.t none
  have hyt_inv : scale p.t⁻¹ y = p.t⁻¹ • y := scale_letter p.t⁻¹ none
  have hexpS : expand (p.shift C) = p.shift (trans y C₀) := by
    simp only [shift, expand_smul, expand_scale, hexpC, y]
  have hexpD : expand (p.D C) = p.D (trans y C₀) := by
    simp only [D, map_sub, expand_smul, hexpC, hexpS, y]
  have h1 : cf (scale p.t⁻¹ (p.D C)) [] = 1 := by simp [p.D_nil hC_one]
  have h2 : cf (scale p.t (p.D C)) [] = 1 := by simp [p.D_nil hC_one]
  have h3 (i : Fin q) : cf (1 + letter i * C) [] = 1 := by simp
  have h4 (i : Fin q) : cf (1 + letter i * p.shift C) [] = 1 := by simp
  have hF : expand (p.cyclicSeries C) =
      elog (scale p.t⁻¹ (p.D (trans y C₀))) -
      elog (scale p.t (p.D (trans y C₀))) -
      ∑ i : Fin q,
        (elog (1 + (letter (some i) + y) * trans y C₀) -
         elog (1 + (letter (some i) + y) * trans y (p.shift C₀))) := by
    unfold cyclicSeries
    rw [map_sub, map_sub, map_sum, expand_elog h1, expand_elog h2,
      expand_scale, expand_scale, hexpD]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, expand_elog (h3 i), expand_elog (h4 i), map_add, map_add, map_one,
      map_mul, map_mul, expand_letter, hexpC, hexpS, p.shift_trans hy0 hyt]
  rw [hF, cyc_sub, cyc_sub, cyc_sum]
  have hD_tr1 : scale p.t⁻¹ (p.D (trans y C₀)) =
      (br (p.back C₀) y)⁻¹ * scale p.t⁻¹ (p.D C₀) * (br y C₀)⁻¹ := by
    rw [p.D_trans hy0 hyt C₀, map_mul, map_mul,
      scale_inv p.t⁻¹ (br_nil hy0 C₀),
      scale_inv p.t⁻¹ (br_nil' hy0 (p.shift C₀)),
      scale_br p.t⁻¹ hyt_inv C₀, scale_br' p.t⁻¹ hyt_inv (p.shift C₀)]
    have hb : p.t⁻¹ • scale p.t⁻¹ (p.shift C₀) = C₀ := p.back_shift C₀
    rw [hb]; rfl
  have hcyc1 : cyc (elog (scale p.t⁻¹ (p.D (trans y C₀)))) W =
      cyc (elog (scale p.t⁻¹ (p.D C₀))) W -
        cyc (elog (br y (p.back C₀))) W - cyc (elog (br y C₀)) W := by
    rw [hD_tr1,
      cyc_elog_mul (by simp [hy0, p.D_nil hC₀_one]) (cf_inv_nil (br_nil' hy0 C₀)),
      cyc_elog_mul (cf_inv_nil (br_nil hy0 (p.back C₀))) (by simp [p.D_nil hC₀_one]),
      cyc_elog_inv (br_nil hy0 (p.back C₀)),
      cyc_elog_inv (br_nil' hy0 C₀),
      cyc_elog_br_comm (p.back C₀) y hy0]
    ring
  have hD_tr2 : scale p.t (p.D (trans y C₀)) =
      (br (p.shift C₀) y)⁻¹ * scale p.t (p.D C₀) * (br y (p.shift (p.shift C₀)))⁻¹ := by
    rw [p.D_trans hy0 hyt C₀, map_mul, map_mul,
      scale_inv p.t (br_nil hy0 C₀),
      scale_inv p.t (br_nil' hy0 (p.shift C₀)),
      scale_br p.t hyt C₀, scale_br' p.t hyt (p.shift C₀)]
    rfl
  have hcyc2 : cyc (elog (scale p.t (p.D (trans y C₀)))) W =
      cyc (elog (scale p.t (p.D C₀))) W -
        cyc (elog (br y (p.shift C₀))) W - cyc (elog (br y (p.shift (p.shift C₀)))) W := by
    rw [hD_tr2,
      cyc_elog_mul (by simp [hy0, p.D_nil hC₀_one]) (cf_inv_nil (br_nil' hy0 _)),
      cyc_elog_mul (cf_inv_nil (br_nil hy0 _)) (by simp [p.D_nil hC₀_one]),
      cyc_elog_inv (br_nil hy0 _),
      cyc_elog_inv (br_nil' hy0 _),
      cyc_elog_br_comm (p.shift C₀) y hy0]
    ring
  have hcyc34 (i : Fin q) :
      cyc (elog (1 + (letter (some i) + y) * trans y C₀) -
           elog (1 + (letter (some i) + y) * trans y (p.shift C₀))) W =
        (cyc (elog (1 + letter (some i) * C₀)) W -
         cyc (elog (1 + letter (some i) * p.shift C₀)) W) +
        (- cyc (elog (br y C₀)) W + cyc (elog (br y (p.shift C₀))) W) := by
    rw [cyc_sub, trans_factor hy0, trans_factor hy0,
      cyc_elog_mul (by simp) (cf_inv_nil (br_nil' hy0 C₀)),
      cyc_elog_mul (by simp) (cf_inv_nil (br_nil' hy0 (p.shift C₀))),
      cyc_elog_inv (br_nil' hy0 C₀),
      cyc_elog_inv (br_nil' hy0 (p.shift C₀))]
    ring
  simp_rw [hcyc34]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hcyc1, hcyc2]
  ring

theorem sum_cyc_cyclicSeries (hcard : (q : ℝ) * p.t = (1 + p.t) ^ 2)
    {C : Series (Fin q)} (hc : p.Solves letter C) (u : List (Fin q)) :
    (∑ i : Fin q, cyc (p.cyclicSeries C) (i :: u)) =
      p.mult (u.length + 1) * cf C u := by
  rw [← cyc_expand_none (p.cyclicSeries C) u]
  set C₀ : Series (Option (Fin q)) := embed C
  set W : List (Option (Fin q)) := none :: u.map some
  have h1 : cf (scale p.t⁻¹ (p.D C)) [] = 1 := by simp [p.D_nil hc.one]
  have h2 : cf (scale p.t (p.D C)) [] = 1 := by simp [p.D_nil hc.one]
  have h3 (i : Fin q) : cf (1 + letter i * C) [] = 1 := by simp
  have h4 (i : Fin q) : cf (1 + letter i * p.shift C) [] = 1 := by simp
  rw [p.cyc_expand_cyclicSeries_trans hc.one hc.one (p.expanded hcard hc) W]
  have hem1 : elog (scale p.t⁻¹ (p.D C₀)) = embed (elog (scale p.t⁻¹ (p.D C))) := by
    have : scale p.t⁻¹ (p.D C₀) = embed (scale p.t⁻¹ (p.D C)) := by
      dsimp only [C₀]; simp only [D, shift, map_sub, embed_smul, embed_scale]
    rw [this, embed_elog h1]
  have hem2 : elog (scale p.t (p.D C₀)) = embed (elog (scale p.t (p.D C))) := by
    have : scale p.t (p.D C₀) = embed (scale p.t (p.D C)) := by
      dsimp only [C₀]; simp only [D, shift, map_sub, embed_smul, embed_scale]
    rw [this, embed_elog h2]
  have hem34 (i : Fin q) :
      cyc (elog (1 + letter (some i) * C₀)) W -
        cyc (elog (1 + letter (some i) * p.shift C₀)) W = 0 := by
    have he3 : elog (1 + letter (some i) * C₀) = embed (elog (1 + letter i * C)) := by
      have : 1 + letter (some i) * C₀ = embed (1 + letter i * C) := by
        dsimp only [C₀]; simp only [map_add, map_one, map_mul, embed_letter]
      rw [this, embed_elog (h3 i)]
    have he4 : elog (1 + letter (some i) * p.shift C₀) =
        embed (elog (1 + letter i * p.shift C)) := by
      have : 1 + letter (some i) * p.shift C₀ = embed (1 + letter i * p.shift C) := by
        dsimp only [C₀]
        simp only [shift, map_add, map_one, map_mul, embed_letter, embed_smul, embed_scale]
      rw [this, embed_elog (h4 i)]
    rw [he3, he4, cyc_embed_none _ u, cyc_embed_none _ u, sub_self]
  rw [Finset.sum_eq_zero fun i _ => hem34 i, hem1, hem2,
    cyc_embed_none _ u, cyc_embed_none _ u]
  have hb_em : p.back C₀ = embed (p.back C) := by
    dsimp only [C₀]; simp only [back, embed_smul, embed_scale]
  have hs1_em : p.shift C₀ = embed (p.shift C) := by
    dsimp only [C₀]; simp only [shift, embed_smul, embed_scale]
  have hs2_em : p.shift (p.shift C₀) = embed (p.shift (p.shift C)) := by
    dsimp only [C₀]; simp only [shift, embed_smul, embed_scale]
  rw [hs2_em, hs1_em, hb_em]
  dsimp only [W]
  rw [cyc_elog_br_left (p.back C) u,
      cyc_elog_br_left C u,
      cyc_elog_br_left (p.shift C) u,
      cyc_elog_br_left (p.shift (p.shift C)) u]
  simp only [cf_back, cf_shift]
  unfold mult
  have hti : p.t ^ (u.length + 1) * p.t⁻¹ ^ (u.length + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ p.tn, one_pow]
  linear_combination (((u.length + 1 : ℕ) : ℝ) * cf C u) * hti

theorem rev_eq {C : Series (Fin q)} (hc : p.Solves letter C) : rev C = C := by
  have hrev_shift : rev (p.shift C) = p.shift (rev C) := by
    simp [shift, rev_scale]
  have hrev_D : rev (p.D C) = p.D (rev C) := by
    simp [D, map_sub, hrev_shift]
  have hD0 : cf (p.D C) [] = 1 := p.D_nil hc.one
  have hDt : cf (scale p.t (p.D C)) [] = 1 := by simp [hD0]
  have heq := congrArg rev hc.eqn
  rw [rev_inv hDt, rev_scale, hrev_D, map_add, rev_inv hD0, hrev_D, map_smul, map_sum] at heq
  have hterm (i : Fin q) :
      rev (term (letter i) (p.shift C)) = term (letter i) (p.shift (rev C)) := by
    have h1 : cf (1 + letter i * p.shift C) [] = 1 := by simp
    unfold term
    rw [rev_mul, rev_letter, rev_inv h1, map_add, rev_one, rev_mul, rev_letter, hrev_shift]
    exact (term_alt (letter_nil i) (p.shift (rev C))).symm
  simp_rw [hterm] at heq
  exact p.unique p.alphabet ⟨by simp [hc.one], heq⟩ hc

theorem cyc_cyclicSeries_reverse {C : Series (Fin q)} (hc : p.Solves letter C)
    (w : List (Fin q)) :
    cyc (p.cyclicSeries C) w.reverse = cyc (p.cyclicSeries C) w := by
  rw [← cyc_rev]
  have hC : rev C = C := p.rev_eq hc
  have hS : rev (p.shift C) = p.shift C := by simp [shift, rev_scale, hC]
  have hD : rev (p.D C) = p.D C := by simp [D, map_sub, hC, hS]
  have h1 : cf (scale p.t⁻¹ (p.D C)) [] = 1 := by simp [p.D_nil hc.one]
  have h2 : cf (scale p.t (p.D C)) [] = 1 := by simp [p.D_nil hc.one]
  have h3 (i : Fin q) : cf (1 + letter i * C) [] = 1 := by simp
  have h4 (i : Fin q) : cf (1 + letter i * p.shift C) [] = 1 := by simp
  unfold cyclicSeries
  simp only [map_sub, map_sum, cyc_sub, cyc_sum]
  rw [cyc_rev_elog h1, cyc_rev_elog h2, rev_scale, rev_scale, hD]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cyc_rev_elog (h3 i), cyc_rev_elog (h4 i), map_add, map_add, rev_one,
    rev_mul, rev_mul, rev_letter, hC, hS]
  have hb1 : 1 + C * letter i = br (-C) (letter i) := by unfold br; noncomm_ring
  have hb2 : 1 + letter i * C = br (letter i) (-C) := by unfold br; noncomm_ring
  have hb3 : 1 + p.shift C * letter i = br (-p.shift C) (letter i) := by unfold br; noncomm_ring
  have hb4 : 1 + letter i * p.shift C = br (letter i) (-p.shift C) := by unfold br; noncomm_ring
  rw [hb1, hb2, hb3, hb4,
    cyc_elog_br_comm (-C) (letter i) (letter_nil i) w,
    cyc_elog_br_comm (-p.shift C) (letter i) (letter_nil i) w]

end HoleExtraction

end Tuning
end TruthMines.Results.CycleColoring
