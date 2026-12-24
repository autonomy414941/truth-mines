module

public import TruthMines.Results.CycleColoring.Gap
public import TruthMines.Results.CycleColoring.MallowsBuilding

/-!
# Skew-derivation identification of the interval series and Mallows untranslate factorization

1. Proves via a `t`-skew derivation `Lt` on `Series (Fin q)` that the canonical solution `C`
   of `p.Solves letter C` satisfies
   `cf C w = buildingNumber p.t w / (qFac p.t w.length * p.a⁻¹ ^ w.length * qInt (w.length + 1) p.t)`
   for every `p : Tuning q`.
2. Under the Mallows `k`-dependent tuning `(q : ℝ) * p.t * [k]_t = (1 + p.t) * [k + 1]_t`,
   deduces `cf C w = phi k p.t w.length * mallowsColoring q p.t w` and proves the two key
   properties of `Chat C := trans (-letter none) (expand C)`:
   - **C1 (`Chat_vanish_none_k`)**: `Chat C` vanishes on every word containing `k` consecutive
     `none` letters;
   - **C2 (`Chat_single_block`)**: on `none^a ++ u.map some ++ none^b` (`u ≠ []`), `cf (Chat C)`
     is a scalar multiple (depending only on `(a, |u|, b)`) of `mallowsColoring q p.t u`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleColoring

open Series

section SkewDerivation

private def deltaAux {α : Type} (t : ℝ) : List α → Series α → ℝ
  | [], _ => 0
  | a :: u, f => t ^ u.length * cf f u + deltaAux t u (tail a f)

private def delta {α : Type} (t : ℝ) (f : Series α) : Series α :=
  make fun w => deltaAux t w f

@[simp] private theorem cf_delta_nil {α : Type} (t : ℝ) (f : Series α) :
    cf (delta t f) [] = 0 := rfl

private theorem tail_delta {α : Type} (t : ℝ) (a : α) (f : Series α) :
    tail a (delta t f) = scale t f + delta t (tail a f) := rfl

private theorem delta_add {α : Type} (t : ℝ) (f g : Series α) :
    delta t (f + g) = delta t f + delta t g := by
  ext w
  induction w generalizing f g with
  | nil => simp [delta, deltaAux]
  | cons a u ih =>
    have htail : tail a (f + g) = tail a f + tail a g := rfl
    have hu := ih (tail a f) (tail a g)
    simp only [delta, cf_make, deltaAux, cf_add, htail] at hu ⊢
    linarith

private theorem delta_smul {α : Type} (t c : ℝ) (f : Series α) :
    delta t (c • f) = c • delta t f := by
  ext w
  induction w generalizing f with
  | nil => simp [delta, deltaAux]
  | cons a u ih =>
    have htail : tail a (c • f) = c • tail a f := rfl
    have hu := ih (tail a f)
    simp only [delta, cf_make, deltaAux, cf_smul, htail] at hu ⊢
    linarith

private theorem delta_zero {α : Type} (t : ℝ) : delta (α := α) t 0 = 0 := by
  simpa using delta_smul (α := α) t 0 0

private theorem delta_sub {α : Type} (t : ℝ) (f g : Series α) :
    delta t (f - g) = delta t f - delta t g := by
  rw [sub_eq_add_neg, delta_add, show (-g : Series α) = (-1 : ℝ) • g by ext; simp,
    delta_smul]
  ext; simp [sub_eq_add_neg]

private theorem cf_delta_eq_sum {α : Type} (t : ℝ) :
    ∀ {n : ℕ} (w : List α) (_hw : w.length = n + 1) (f : Series α),
      cf (delta t f) w =
        ∑ i : Fin (n + 1), t ^ (n - i.val) * cf f (w.eraseIdx i.val)
  | 0, w, hw, f => by
    rcases w with _ | ⟨a, _ | _⟩
    · simp at hw
    · rw [Fin.sum_univ_one]
      simp [delta, deltaAux]
    · simp at hw
  | n + 1, w, hw, f => by
    rcases w with _ | ⟨a, u⟩
    · simp at hw
    · have hu : u.length = n + 1 := by simpa using hw
      change t ^ u.length * cf f u + cf (delta t (tail a f)) u = _
      rw [hu, cf_delta_eq_sum t u hu (tail a f)]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, List.eraseIdx_zero, List.tail_cons,
        Fin.val_succ, Nat.succ_sub_succ_eq_sub, List.eraseIdx_cons_succ, cf_tail]

private def dupAux {α : Type} [DecidableEq α] (t : ℝ) : List α → Series α → ℝ
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: u, f =>
      (if a = b then t ^ u.length * cf f (a :: u) else 0) + dupAux t (b :: u) (tail a f)

private def dup {α : Type} [DecidableEq α] (t : ℝ) (f : Series α) : Series α :=
  make fun w => dupAux t w f

@[simp] private theorem cf_dup_nil {α : Type} [DecidableEq α] (t : ℝ) (f : Series α) :
    cf (dup t f) [] = 0 := rfl

@[simp] private theorem cf_dup_single {α : Type} [DecidableEq α] (t : ℝ) (a : α) (f : Series α) :
    cf (dup t f) [a] = 0 := rfl

private theorem tail_dup {α : Type} [DecidableEq α] (t : ℝ) (a : α) (f : Series α) :
    tail a (dup t f) = letter a * scale t (tail a f) + dup t (tail a f) := by
  ext u
  rcases u with _ | ⟨b, v⟩
  · simp [dup, dupAux]
  · simp only [cf_tail, cf_add, cf_letter_mul, cf_scale, dup, cf_make, dupAux]
    rcases eq_or_ne a b with rfl | hne
    · simp
    · have hne' : b ≠ a := Ne.symm hne
      simp [hne, hne']

private theorem dup_add {α : Type} [DecidableEq α] (t : ℝ) (f g : Series α) :
    dup t (f + g) = dup t f + dup t g := by
  ext w
  induction w using List.recOn generalizing f g with
  | nil => simp
  | cons a u ih =>
    change cf (tail a (dup t (f + g))) u = cf (tail a (dup t f) + tail a (dup t g)) u
    have htail : tail a (f + g) = tail a f + tail a g := rfl
    have hu := ih (tail a f) (tail a g)
    rw [tail_dup, tail_dup, tail_dup, htail, map_add, mul_add]
    simp only [cf_add] at hu ⊢
    linarith

private theorem dup_smul {α : Type} [DecidableEq α] (t c : ℝ) (f : Series α) :
    dup t (c • f) = c • dup t f := by
  ext w
  induction w using List.recOn generalizing f with
  | nil => simp
  | cons a u ih =>
    change cf (tail a (dup t (c • f))) u = c * cf (tail a (dup t f)) u
    have htail : tail a (c • f) = c • tail a f := rfl
    have hu := ih (tail a f)
    rw [tail_dup, tail_dup, htail, scale_smul, mul_smul_comm]
    simp only [cf_add, cf_smul] at hu ⊢
    linarith

private theorem dup_zero {α : Type} [DecidableEq α] (t : ℝ) : dup (α := α) t 0 = 0 := by
  simpa using dup_smul (α := α) t 0 0

private theorem dup_sub {α : Type} [DecidableEq α] (t : ℝ) (f g : Series α) :
    dup t (f - g) = dup t f - dup t g := by
  rw [sub_eq_add_neg, dup_add, show (-g : Series α) = (-1 : ℝ) • g by ext; simp, dup_smul]
  ext; simp [sub_eq_add_neg]

private theorem cf_dup_eq_sum {α : Type} [DecidableEq α] (t : ℝ) :
    ∀ {n : ℕ} (w : List α) (hw : w.length = n + 1) (f : Series α),
      cf (dup t f) w =
        ∑ j : Fin n,
          if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
            t ^ (n - 1 - j.val) * cf f (w.eraseIdx (j.val + 1))
          else 0
  | 0, w, hw, f => by
    rcases w with _ | ⟨a, _ | _⟩
    · simp at hw
    · simp
    · simp at hw
  | n + 1, w, hw, f => by
    rcases w with _ | ⟨a, _ | ⟨b, v⟩⟩
    · simp at hw
    · simp at hw
    · have hv : (b :: v).length = n + 1 := by simpa using hw
      have hvl : v.length = n := by simpa using hv
      change (if a = b then t ^ v.length * cf f (a :: v) else 0) +
        cf (dup t (tail a f)) (b :: v) = _
      rw [hvl, cf_dup_eq_sum t (b :: v) hv (tail a f)]
      conv_rhs => rw [Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, Nat.add_sub_cancel, List.eraseIdx_cons_succ, cf_tail]
      rw [show n - (j.val + 1) = n - 1 - j.val by omega]
      rfl

private theorem dup_mul {α : Type} [DecidableEq α] (t : ℝ) (f g : Series α) :
    dup t (f * g) = dup t f * scale t g + f * dup t g := by
  ext w
  induction w generalizing f g with
  | nil => simp
  | cons a u ih =>
    change cf (tail a (dup t (f * g))) u =
      cf (tail a (dup t f * scale t g + f * dup t g)) u
    have h1 : tail a (dup t f * scale t g) = tail a (dup t f) * scale t g := by
      rw [tail_mul, cf_dup_nil, zero_smul, zero_add]
    have h2 : tail a (f * dup t g) = cf f [] • tail a (dup t g) + tail a f * dup t g :=
      tail_mul a f (dup t g)
    have ht_add : tail a (dup t f * scale t g + f * dup t g) =
        tail a (dup t f * scale t g) + tail a (f * dup t g) := rfl
    rw [tail_dup, tail_mul, map_add, scale_smul, map_mul, dup_add, dup_smul,
      ht_add, h1, h2, tail_dup t a f, tail_dup t a g]
    have hu := ih (tail a f) g
    simp only [cf_add, cf_smul, mul_add, add_mul, mul_smul_comm, mul_assoc] at hu ⊢
    linarith

private def Yall (q : ℕ) : Series (Fin q) :=
  ∑ i : Fin q, letter i

@[simp] private theorem cf_Yall_nil (q : ℕ) : cf (Yall q) [] = 0 := by
  simp [Yall]

private theorem tail_Yall (q : ℕ) (a : Fin q) : tail a (Yall q) = 1 := by
  ext u
  by_cases hu : u = [] <;> simp [Yall, hu]

private theorem scale_Yall (q : ℕ) (t : ℝ) : scale t (Yall q) = t • Yall q := by
  simp [Yall, map_sum, Finset.smul_sum]

private theorem cf_mul_Yall {q d : ℕ} (f : Series (Fin q)) {w : List (Fin q)}
    (hw : w.length = d + 1) :
    cf (f * Yall q) w = cf f (w.take d) := by
  induction d generalizing f w with
  | zero =>
    rcases w with _ | ⟨a, _ | _⟩
    · simp at hw
    · rw [cf_mul_cons, cf_mul_nil, cf_Yall_nil, mul_zero, add_zero]
      have h1 : cf (Yall q) [a] = 1 := by
        change cf (tail a (Yall q)) [] = 1
        rw [tail_Yall]; simp
      simp [h1]
    · simp at hw
  | succ d ih =>
    rcases w with _ | ⟨a, u⟩
    · simp at hw
    · have hu : u.length = d + 1 := by simpa using hw
      have hu_ne : u ≠ [] := by intro h; simp [h] at hu
      have hy0 : cf (Yall q) (a :: u) = 0 := by
        change cf (tail a (Yall q)) u = 0
        rw [tail_Yall]; simp [hu_ne]
      rw [cf_mul_cons, hy0, mul_zero, zero_add, ih (tail a f) hu]
      rfl

private def Psi {q : ℕ} (t : ℝ) (f : Series (Fin q)) : Series (Fin q) :=
  f * Yall q - delta t f

@[simp] private theorem cf_Psi_nil {q : ℕ} (t : ℝ) (f : Series (Fin q)) :
    cf (Psi t f) [] = 0 := by
  simp [Psi]

private theorem tail_Psi {q : ℕ} (t : ℝ) (a : Fin q) (f : Series (Fin q)) :
    tail a (Psi t f) = cf f [] • (1 : Series (Fin q)) - scale t f + Psi t (tail a f) := by
  ext u
  have hy : cf (Yall q) (a :: u) = cf (1 : Series (Fin q)) u :=
    congrArg (fun s => cf s u) (tail_Yall q a)
  have hd : cf (delta t f) (a :: u) = cf (scale t f) u + cf (delta t (tail a f)) u := rfl
  simp only [Psi, cf_tail, cf_sub, cf_add, cf_smul, cf_mul_cons, hy, hd]
  ring

private theorem Psi_add {q : ℕ} (t : ℝ) (f g : Series (Fin q)) :
    Psi t (f + g) = Psi t f + Psi t g := by
  unfold Psi
  rw [add_mul, delta_add]
  abel

private theorem Psi_sub {q : ℕ} (t : ℝ) (f g : Series (Fin q)) :
    Psi t (f - g) = Psi t f - Psi t g := by
  unfold Psi
  rw [sub_mul, delta_sub]
  abel

private theorem Psi_smul {q : ℕ} (t c : ℝ) (f : Series (Fin q)) :
    Psi t (c • f) = c • Psi t f := by
  unfold Psi
  rw [smul_mul_assoc, delta_smul, smul_sub]

private theorem Psi_one {q : ℕ} (t : ℝ) : Psi (q := q) t 1 = 0 := by
  ext w
  induction w with
  | nil => simp
  | cons a u _ =>
    change cf (tail a (Psi t (1 : Series (Fin q)))) u = 0
    have ht1 : tail a (1 : Series (Fin q)) = 0 := by ext; simp
    rw [tail_Psi, ht1]
    simp [Psi, delta_zero]

private theorem Psi_mul {q : ℕ} (t : ℝ) (f g : Series (Fin q)) :
    Psi t (f * g) = Psi t f * scale t g + f * Psi t g := by
  ext w
  induction w generalizing f g with
  | nil => simp
  | cons a u ih =>
    change cf (tail a (Psi t (f * g))) u =
      cf (tail a (Psi t f * scale t g) + tail a (f * Psi t g)) u
    have h1 : tail a (Psi t f * scale t g) = tail a (Psi t f) * scale t g := by
      rw [tail_mul, cf_Psi_nil, zero_smul, zero_add]
    have h2 : tail a (f * Psi t g) = cf f [] • tail a (Psi t g) + tail a f * Psi t g :=
      tail_mul a f (Psi t g)
    rw [tail_Psi, tail_mul, Psi_add, Psi_smul, h1, h2, tail_Psi t a f, tail_Psi t a g]
    have hu := ih (tail a f) g
    simp only [cf_mul_nil, map_mul, cf_add, cf_sub, cf_smul, add_mul, sub_mul,
      smul_mul_assoc, one_mul, smul_add, smul_sub, smul_smul] at hu ⊢
    linarith

private theorem Psi_letter {q : ℕ} (t : ℝ) (i : Fin q) :
    Psi t (letter i) = - (t • (Yall q * letter i)) := by
  ext w
  rcases w with _ | ⟨a, u⟩
  · simp
  · change cf (tail a (Psi t (letter i))) u = - (t * cf (tail a (Yall q * letter i)) u)
    have hty : tail a (Yall q * letter i) = letter i := by
      rw [tail_mul, cf_Yall_nil, zero_smul, zero_add, tail_Yall, one_mul]
    rw [tail_Psi, hty, letter_nil, zero_smul, zero_sub, scale_letter, tail_letter]
    rcases eq_or_ne a i with rfl | hne
    · simp [Psi_one]
    · have hp0 : Psi (q := q) t 0 = 0 := by simpa using Psi_smul (q := q) t 0 0
      simp [hne, hp0]

private theorem dup_one {q : ℕ} (t : ℝ) : dup (α := Fin q) t 1 = 0 := by
  ext w
  rcases w with _ | ⟨a, u⟩
  · simp
  · change cf (tail a (dup t (1 : Series (Fin q)))) u = 0
    have ht1 : tail a (1 : Series (Fin q)) = 0 := by ext; simp
    rw [tail_dup, ht1, map_zero, mul_zero, dup_zero, add_zero, cf_zero]

private theorem dup_letter {q : ℕ} (t : ℝ) (i : Fin q) :
    dup t (letter i) = letter i * letter i := by
  ext w
  rcases w with _ | ⟨a, u⟩
  · simp
  · change cf (tail a (dup t (letter i))) u = cf (tail a (letter i * letter i)) u
    rw [tail_dup, tail_mul, letter_nil, zero_smul, zero_add, tail_letter]
    rcases eq_or_ne a i with rfl | hne
    · simp [dup_one]
    · simp [hne, dup_zero]

private theorem tail_scale {α : Type} (t : ℝ) (a : α) (f : Series α) :
    tail a (scale t f) = t • scale t (tail a f) := by
  ext u
  simp [pow_succ']
  ring

private theorem delta_scale {α : Type} (t : ℝ) (f : Series α) :
    t • delta t (scale t f) = scale t (delta t f) := by
  ext w
  induction w generalizing f with
  | nil => simp
  | cons a u ih =>
    change t * cf (tail a (delta t (scale t f))) u =
      cf (tail a (scale t (delta t f))) u
    rw [tail_delta, tail_scale, tail_scale, tail_delta, map_add, delta_smul]
    have hu := ih (tail a f)
    simp only [cf_add, cf_smul] at hu ⊢
    rw [hu]

private theorem Psi_scale {q : ℕ} (t : ℝ) (f : Series (Fin q)) :
    t • Psi t (scale t f) = scale t (Psi t f) := by
  unfold Psi
  rw [map_sub, map_mul, scale_Yall, mul_smul_comm, smul_sub, delta_scale]

private theorem dup_scale {q : ℕ} (t : ℝ) (f : Series (Fin q)) :
    t • dup t (scale t f) = scale t (dup t f) := by
  ext w
  induction w generalizing f with
  | nil => simp
  | cons a u ih =>
    change t * cf (tail a (dup t (scale t f))) u =
      cf (tail a (scale t (dup t f))) u
    rw [tail_dup, tail_scale, tail_scale, tail_dup, map_add, map_mul, scale_letter,
      smul_mul_assoc, scale_smul, mul_smul_comm, dup_smul]
    have hu := ih (tail a f)
    simp only [cf_add, cf_smul] at hu ⊢
    rw [hu]

private def Lt {q : ℕ} (p : Tuning q) (f : Series (Fin q)) : Series (Fin q) :=
  (p.s * p.a) • Psi p.t f + (p.s * p.t) • dup p.t f

@[simp] private theorem cf_Lt_nil {q : ℕ} (p : Tuning q) (f : Series (Fin q)) :
    cf (Lt p f) [] = 0 := by
  simp [Lt]

private theorem Lt_add {q : ℕ} (p : Tuning q) (f g : Series (Fin q)) :
    Lt p (f + g) = Lt p f + Lt p g := by
  unfold Lt; rw [Psi_add, dup_add]; module

private theorem Lt_sub {q : ℕ} (p : Tuning q) (f g : Series (Fin q)) :
    Lt p (f - g) = Lt p f - Lt p g := by
  unfold Lt; rw [Psi_sub, dup_sub]; module

private theorem Lt_smul {q : ℕ} (p : Tuning q) (c : ℝ) (f : Series (Fin q)) :
    Lt p (c • f) = c • Lt p f := by
  unfold Lt; rw [Psi_smul, dup_smul]; module

private theorem Lt_sum {q : ℕ} {ι : Type} (p : Tuning q) (s : Finset ι)
    (f : ι → Series (Fin q)) :
    Lt p (∑ i ∈ s, f i) = ∑ i ∈ s, Lt p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lt_smul p 0 0
  | @insert i s hi ih => rw [Finset.sum_insert hi, Lt_add, ih, Finset.sum_insert hi]

private theorem Lt_one {q : ℕ} (p : Tuning q) : Lt p 1 = 0 := by
  simp [Lt, Psi_one, dup_one]

private theorem Lt_mul {q : ℕ} (p : Tuning q) (f g : Series (Fin q)) :
    Lt p (f * g) = Lt p f * scale p.t g + f * Lt p g := by
  unfold Lt
  rw [Psi_mul, dup_mul]
  simp only [smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  abel

private theorem Lt_letter {q : ℕ} (p : Tuning q) (i : Fin q) :
    Lt p (letter i) =
      - ((p.s * p.a * p.t) • (Yall q * letter i)) + (p.s * p.t) • (letter i * letter i) := by
  unfold Lt
  rw [Psi_letter, dup_letter, smul_neg, smul_smul]

private theorem Lt_scale {q : ℕ} (p : Tuning q) (f : Series (Fin q)) :
    p.t • Lt p (scale p.t f) = scale p.t (Lt p f) := by
  unfold Lt
  rw [map_add, scale_smul, scale_smul, ← Psi_scale, ← dup_scale]
  module

private theorem cf_delta_degrees {α : Type} (t : ℝ) (r : ℕ → ℝ) (f : Series α) :
    ∀ {d : ℕ} (w : List α) (_hw : w.length = d + 1),
      cf (delta t (degrees r f)) w = r d * cf (delta t f) w
  | 0, w, hw => by
    rcases w with _ | ⟨a, _ | _⟩
    · simp at hw
    · simp [delta, deltaAux, degrees]
    · simp at hw
  | d + 1, w, hw => by
    rcases w with _ | ⟨a, u⟩
    · simp at hw
    · have hu : u.length = d + 1 := by simpa using hw
      have htail : tail a (degrees r f) = degrees (fun m => r (m + 1)) (tail a f) := rfl
      change t ^ u.length * cf (degrees r f) u + cf (delta t (tail a (degrees r f))) u =
        r (d + 1) * (t ^ u.length * cf f u + cf (delta t (tail a f)) u)
      rw [htail, cf_delta_degrees t (fun m => r (m + 1)) (tail a f) u hu]
      simp only [degrees, cf_make, hu]
      ring

private theorem cf_dup_degrees {α : Type} [DecidableEq α] (t : ℝ) (r : ℕ → ℝ) (f : Series α) :
    ∀ {d : ℕ} (w : List α) (_hw : w.length = d + 1),
      cf (dup t (degrees r f)) w = r d * cf (dup t f) w
  | 0, w, hw => by
    rcases w with _ | ⟨a, _ | _⟩
    · simp at hw
    · simp
    · simp at hw
  | d + 1, w, hw => by
    rcases w with _ | ⟨a, _ | ⟨b, v⟩⟩
    · simp at hw
    · simp at hw
    · have hv : (b :: v).length = d + 1 := by simpa using hw
      have hvl : v.length = d := by simpa using hv
      have htail : tail a (degrees r f) = degrees (fun m => r (m + 1)) (tail a f) := rfl
      change (if a = b then t ^ v.length * cf (degrees r f) (a :: v) else 0) +
          cf (dup t (tail a (degrees r f))) (b :: v) =
        r (d + 1) * ((if a = b then t ^ v.length * cf f (a :: v) else 0) +
          cf (dup t (tail a f)) (b :: v))
      rw [htail, cf_dup_degrees t (fun m => r (m + 1)) (tail a f) (b :: v) hv]
      simp only [degrees, cf_make, List.length_cons, hvl]
      split_ifs <;> ring

private theorem cf_Lt_degrees {q d : ℕ} (p : Tuning q) (r : ℕ → ℝ) (f : Series (Fin q))
    {w : List (Fin q)} (hw : w.length = d + 1) :
    cf (Lt p (degrees r f)) w = r d * cf (Lt p f) w := by
  have hlen_take : (w.take d).length = d := by simp [hw]
  unfold Lt Psi
  simp only [cf_add, cf_smul, cf_sub, cf_mul_Yall _ hw]
  rw [cf_delta_degrees p.t r f w hw, cf_dup_degrees p.t r f w hw]
  simp only [degrees, cf_make, hlen_take]
  ring

private theorem cf_Lt_eq_zero_of_deg_zero {q d : ℕ} (p : Tuning q) {f : Series (Fin q)}
    (hf : ∀ u : List (Fin q), u.length = d → cf f u = 0)
    {w : List (Fin q)} (hw : w.length = d + 1) :
    cf (Lt p f) w = 0 := by
  have hlen_take : (w.take d).length = d := by simp [hw]
  unfold Lt Psi
  simp only [cf_add, cf_smul, cf_sub, cf_mul_Yall _ hw, hf _ hlen_take,
    cf_delta_eq_sum p.t w hw f, cf_dup_eq_sum p.t w hw f]
  have hd0 : ∑ i : Fin (d + 1), p.t ^ (d - i.val) * cf f (w.eraseIdx i.val) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : (w.eraseIdx i.val).length = d := by
      rw [List.length_eraseIdx, hw]
      simp only [i.isLt, ↓reduceIte, Nat.add_sub_cancel]
    rw [hf _ hle, mul_zero]
  have hdup0 : (∑ j : Fin d,
      if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
        p.t ^ (d - 1 - j.val) * cf f (w.eraseIdx (j.val + 1))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hle : (w.eraseIdx (j.val + 1)).length = d := by
      rw [List.length_eraseIdx, hw]
      have hj : j.val + 1 < d + 1 := Nat.succ_lt_succ j.isLt
      simp only [hj, ↓reduceIte, Nat.add_sub_cancel]
    rw [hf _ hle, mul_zero, ite_self]
  rw [hd0, hdup0]
  ring

/-- Normalized building-number series `W_mal` (`p.D (Cmal p) = Wmal p`). -/
def Wmal {q : ℕ} (p : Tuning q) : Series (Fin q) :=
  make fun w => buildingNumber p.t w / (qFac p.t w.length * p.a⁻¹ ^ w.length)

/-- Canonical Mallows presentation of the interval generating series `C`. -/
def Cmal {q : ℕ} (p : Tuning q) : Series (Fin q) :=
  make fun w => cf (Wmal p) w / qInt (w.length + 1) p.t

@[simp] theorem cf_Wmal_nil {q : ℕ} (p : Tuning q) : cf (Wmal p) [] = 1 := by
  simp [Wmal, qFac]

@[simp] theorem cf_Cmal_nil {q : ℕ} (p : Tuning q) : cf (Cmal p) [] = 1 := by
  simp [Cmal]

private theorem cf_Wmal_single {q : ℕ} (p : Tuning q) (i : Fin q) :
    cf (Wmal p) [i] = p.a := by
  have hb : buildingNumber p.t [i] = 1 := by
    rw [buildingNumber_rec p.t [i] (n := 0) rfl]
    have hch : ([i] : List (Fin q)).IsChain (· ≠ ·) := List.isChain_singleton i
    simp [hch]
  simp [Wmal, hb, qFac]

theorem D_Cmal {q : ℕ} (p : Tuning q) : p.D (Cmal p) = Wmal p := by
  ext w
  rw [p.cf_D, Cmal, cf_make]
  have hq : qInt (w.length + 1) p.t ≠ 0 :=
    (qInt_pos (Nat.succ_pos w.length) p.pos).ne'
  have hs : p.s ≠ 0 := p.sn
  have hmul : 1 - p.t ^ (w.length + 1) = qInt (w.length + 1) p.t * p.s :=
    (qInt_mul_sub (w.length + 1) p.t).symm
  rw [hmul]
  field_simp [hq, hs]

private theorem Wmal_diff {q : ℕ} (p : Tuning q) :
    Wmal p - scale p.t (Wmal p) =
      (p.s * p.a) • delta p.t (Wmal p) - (p.s * p.t) • dup p.t (Wmal p) := by
  ext w
  rcases eq_or_ne w [] with rfl | hne
  · simp
  · obtain ⟨n, hw⟩ : ∃ n, w.length = n + 1 :=
      ⟨w.length - 1, Nat.eq_add_of_sub_eq (List.length_pos_iff.mpr hne) rfl⟩
    simp only [cf_sub, cf_scale, cf_smul, cf_delta_eq_sum p.t w hw,
      cf_dup_eq_sum p.t w hw]
    have hrec := buildingNumber_rec_sub p.t w hw
    have hfn : qFac p.t n * p.a⁻¹ ^ n ≠ 0 :=
      mul_ne_zero (qFac_pos p.pos n).ne' (pow_ne_zero n (inv_ne_zero p.an))
    have hq1 : qInt (n + 1) p.t ≠ 0 := (qInt_pos (Nat.succ_pos n) p.pos).ne'
    have hbw (u : List (Fin q)) (hu : u.length = n) :
        buildingNumber p.t u = cf (Wmal p) u * (qFac p.t n * p.a⁻¹ ^ n) := by
      simp only [Wmal, cf_make, hu]
      exact (div_mul_cancel₀ _ hfn).symm
    have hs1 :
        (∑ i : Fin (n + 1), p.t ^ (n - i.val) * buildingNumber p.t (w.eraseIdx i.val)) =
          (qFac p.t n * p.a⁻¹ ^ n) *
            ∑ i : Fin (n + 1), p.t ^ (n - i.val) * cf (Wmal p) (w.eraseIdx i.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : (w.eraseIdx i.val).length = n := by
        rw [List.length_eraseIdx, hw]
        simp only [i.isLt, ↓reduceIte, Nat.add_sub_cancel]
      rw [hbw _ hle]; ring
    have hs2 :
        (∑ j : Fin n,
          if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
            p.t ^ (n - 1 - j.val) * buildingNumber p.t (w.eraseIdx (j.val + 1))
          else 0) =
        (qFac p.t n * p.a⁻¹ ^ n) *
          ∑ j : Fin n,
            if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
              p.t ^ (n - 1 - j.val) * cf (Wmal p) (w.eraseIdx (j.val + 1))
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle : (w.eraseIdx (j.val + 1)).length = n := by
        rw [List.length_eraseIdx, hw]
        have hj : j.val + 1 < n + 1 := Nat.succ_lt_succ j.isLt
        simp only [hj, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs
      · rw [hbw _ hle]; ring
      · ring
    set S1 := ∑ i : Fin (n + 1), p.t ^ (n - i.val) * cf (Wmal p) (w.eraseIdx i.val)
    set S2 := ∑ j : Fin n,
      if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
        p.t ^ (n - 1 - j.val) * cf (Wmal p) (w.eraseIdx (j.val + 1))
      else 0
    have hrec' : buildingNumber p.t w =
        (qFac p.t n * p.a⁻¹ ^ n) * S1 - (1 + p.t) * ((qFac p.t n * p.a⁻¹ ^ n) * S2) := by
      rw [hrec, hs1]
      congr 2
      rw [← hs2]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp_all
    have hW_w : cf (Wmal p) w =
        buildingNumber p.t w / ((qFac p.t n * p.a⁻¹ ^ n) * qInt (n + 1) p.t * p.a⁻¹) := by
      simp only [Wmal, cf_make, hw, qFac, pow_succ]
      ring
    have ha_id : (1 + p.t) * p.a = p.t := by
      unfold Tuning.a
      have h1t : (1 + p.t) ≠ 0 := (add_pos one_pos p.pos).ne'
      exact mul_div_cancel₀ p.t h1t
    have hq_sub : 1 - p.t ^ (n + 1) = qInt (n + 1) p.t * p.s :=
      (qInt_mul_sub (n + 1) p.t).symm
    have han : p.a ≠ 0 := p.an
    rw [hw, hW_w, hrec']
    have hdiv :
        ((qFac p.t n * p.a⁻¹ ^ n) * S1 - (1 + p.t) * ((qFac p.t n * p.a⁻¹ ^ n) * S2)) /
          ((qFac p.t n * p.a⁻¹ ^ n) * qInt (n + 1) p.t * p.a⁻¹) =
        (p.a * S1 - p.t * S2) / qInt (n + 1) p.t := by
      have hainv : p.a⁻¹ ≠ 0 := inv_ne_zero han
      have hfac : qFac p.t n ≠ 0 := (qFac_pos p.pos n).ne'
      have hapow : p.a⁻¹ ^ n ≠ 0 := pow_ne_zero n hainv
      field_simp [hfac, hapow, hq1, han, hainv]
      linear_combination (- S2) * ha_id
    rw [hdiv]
    calc (p.a * S1 - p.t * S2) / qInt (n + 1) p.t -
            p.t ^ (n + 1) * ((p.a * S1 - p.t * S2) / qInt (n + 1) p.t)
        = (1 - p.t ^ (n + 1)) * ((p.a * S1 - p.t * S2) / qInt (n + 1) p.t) := by ring
      _ = p.s * (p.a * S1 - p.t * S2) := by
            rw [hq_sub]; field_simp [hq1]
      _ = p.s * p.a * S1 - p.s * p.t * S2 := by ring

private theorem Lt_Wmal {q : ℕ} (p : Tuning q) :
    Lt p (Wmal p) = Wmal p * ((p.s * p.a) • Yall q - 1) + scale p.t (Wmal p) := by
  have h1 : Lt p (Wmal p) =
      (p.s * p.a) • (Wmal p * Yall q) -
        ((p.s * p.a) • delta p.t (Wmal p) - (p.s * p.t) • dup p.t (Wmal p)) := by
    unfold Lt Psi; module
  rw [h1, ← Wmal_diff p]
  noncomm_ring

private theorem Lt_shift_Cmal {q : ℕ} (p : Tuning q) :
    Lt p (p.shift (Cmal p)) =
      p.s • (1 : Series (Fin q)) - p.s • scale p.t (Wmal p) +
        (p.s * p.a) • (p.shift (Cmal p) * Yall q) := by
  let r : ℕ → ℝ := fun d => p.t ^ (d + 1) / qInt (d + 1) p.t
  have hdeg : p.shift (Cmal p) = degrees r (Wmal p) := by
    ext u
    simp only [Tuning.cf_shift, Cmal, degrees, cf_make, r]
    ring
  ext w
  rcases eq_or_ne w [] with rfl | hne
  · simp [cf_Wmal_nil]
  · obtain ⟨d, hw⟩ : ∃ d, w.length = d + 1 :=
      ⟨w.length - 1, Nat.eq_add_of_sub_eq (List.length_pos_iff.mpr hne) rfl⟩
    rw [hdeg, cf_Lt_degrees p r (Wmal p) hw, Lt_Wmal]
    have h1w : cf (1 : Series (Fin q)) w = 0 := by simp [hne]
    have hlen_take : (w.take d).length = d := by simp [hw]
    have hq1 : qInt (d + 1) p.t ≠ 0 := (qInt_pos (Nat.succ_pos d) p.pos).ne'
    have hq_sub : 1 - p.t ^ (d + 1) = qInt (d + 1) p.t * p.s :=
      (qInt_mul_sub (d + 1) p.t).symm
    simp only [cf_add, cf_sub, cf_smul, h1w, mul_zero, zero_sub, mul_sub, mul_one,
      mul_smul_comm, cf_mul_Yall _ hw, cf_scale, degrees, cf_make, hlen_take, hw, r]
    calc p.t ^ (d + 1) / qInt (d + 1) p.t *
            (p.s * p.a * cf (Wmal p) (w.take d) - cf (Wmal p) w +
              p.t ^ (d + 1) * cf (Wmal p) w)
        = p.s * p.a * (p.t ^ (d + 1) / qInt (d + 1) p.t * cf (Wmal p) (w.take d)) -
            (p.t ^ (d + 1) / qInt (d + 1) p.t) * ((1 - p.t ^ (d + 1)) * cf (Wmal p) w) := by
          ring
      _ = - (p.s * (p.t ^ (d + 1) * cf (Wmal p) w)) +
            p.s * p.a * (p.t ^ (d + 1) / qInt (d + 1) p.t * cf (Wmal p) (w.take d)) := by
          rw [hq_sub]; field_simp [hq1]; ring

/-- Every `p : Tuning q` satisfies `p.Solves letter (Cmal p)`. -/
theorem solves_Cmal {q : ℕ} (p : Tuning q) : p.Solves letter (Cmal p) := by
  refine ⟨cf_Cmal_nil p, ?_⟩
  rw [D_Cmal p]
  set W := Wmal p
  set S := p.shift (Cmal p)
  have hW0 : cf W [] = 1 := cf_Wmal_nil p
  set U := W⁻¹
  have hWU : W * U = 1 := mul_inv hW0
  have hUW : U * W = 1 := inv_mul hW0
  have hLt_U : Lt p U = (1 - (p.s * p.a) • Yall q) * scale p.t U - U := by
    have h0 : Lt p (W * U) = 0 := by rw [hWU, Lt_one]
    rw [Lt_mul, Lt_Wmal] at h0
    have hsc : scale p.t W * scale p.t U = 1 := by
      rw [← map_mul, hWU, map_one]
    have h1 : W * (((p.s * p.a) • Yall q - 1) * scale p.t U + Lt p U) + 1 = 0 := by
      calc W * (((p.s * p.a) • Yall q - 1) * scale p.t U + Lt p U) + 1
          = W * (((p.s * p.a) • Yall q - 1) * scale p.t U) +
              scale p.t W * scale p.t U + W * Lt p U := by
                rw [hsc]; noncomm_ring
        _ = (W * ((p.s * p.a) • Yall q - 1) + scale p.t W) * scale p.t U + W * Lt p U := by
              noncomm_ring
        _ = 0 := h0
    have h2 := congrArg (fun z => U * z) h1
    simp only [mul_add, mul_one, mul_zero, ← mul_assoc U W, hUW, one_mul] at h2
    -- `((p.s * p.a) • Yall q - 1) * scale p.t U + Lt p U + U = 0`
    calc Lt p U
        = (((p.s * p.a) • Yall q - 1) * scale p.t U + Lt p U + U) -
            ((p.s * p.a) • Yall q - 1) * scale p.t U - U := by abel
      _ = (1 - (p.s * p.a) • Yall q) * scale p.t U - U := by
            rw [h2]; noncomm_ring
  have hLt_dU :
      Lt p (scale p.t U - U) =
        (p.t⁻¹ • (1 : Series (Fin q)) - (p.s * p.a) • Yall q) *
          scale p.t (scale p.t U - U) - (scale p.t U - U) := by
    have hsc : p.t • Lt p (scale p.t U) =
        ((1 : Series (Fin q)) - (p.s * p.a * p.t) • Yall q) *
          scale p.t (scale p.t U) - scale p.t U := by
      rw [Lt_scale, hLt_U, map_sub, map_mul, map_sub, map_one, scale_smul,
        scale_Yall, smul_smul]
    have hsc' : Lt p (scale p.t U) =
        (p.t⁻¹ • (1 : Series (Fin q)) - (p.s * p.a) • Yall q) *
          scale p.t (scale p.t U) - p.t⁻¹ • scale p.t U := by
      have h := congrArg (fun z => p.t⁻¹ • z) hsc
      rw [smul_smul, inv_mul_cancel₀ p.tn, one_smul, smul_sub, ← smul_mul_assoc,
        smul_sub, smul_smul] at h
      have hpt : p.t⁻¹ * (p.s * p.a * p.t) = p.s * p.a := by
        field_simp [p.tn]
      rwa [hpt] at h
    rw [Lt_sub, hsc', hLt_U, map_sub]
    simp only [sub_mul, mul_sub, one_mul, smul_mul_assoc]
    abel
  have hLt_T (i : Fin q) :
      Lt p (Tuning.term (letter i) S) =
        (p.t⁻¹ • (1 : Series (Fin q)) - (p.s * p.a) • Yall q) *
          scale p.t (Tuning.term (letter i) S) - Tuning.term (letter i) S := by
    set A := (1 : Series (Fin q)) + letter i * S
    set T := Tuning.term (letter i) S
    have hA0 : cf A [] = 1 := by simp [A]
    have hAT : A * T = letter i := mul_inv_cancel hA0 (letter i)
    have hscAT : (1 + letter i * p.shift S) * scale p.t T = p.t • letter i := by
      have h := congrArg (scale p.t) hAT
      rw [map_mul, scale_letter] at h
      have hscA : scale p.t A = 1 + letter i * p.shift S := by
        simp only [A, map_add, map_one, map_mul, scale_letter, Tuning.shift,
          smul_mul_assoc, mul_smul_comm]
      rwa [hscA] at h
    have hshT : letter i * p.shift S * scale p.t T = p.t • letter i - scale p.t T := by
      calc letter i * p.shift S * scale p.t T
          = (1 + letter i * p.shift S) * scale p.t T - scale p.t T := by noncomm_ring
        _ = p.t • letter i - scale p.t T := by rw [hscAT]
    have hdiffS : S - p.shift S = (p.s * p.t) • scale p.t W := by
      simpa [S, W, D_Cmal p] using p.shift_diff (Cmal p)
    have hLtA : Lt p A =
        (- ((p.s * p.a) • (Yall q * letter i)) + p.s • (letter i * letter i)) * p.shift S +
          letter i * (p.s • (1 : Series (Fin q)) - p.s • scale p.t W +
            (p.s * p.a) • (S * Yall q)) := by
      have h1 : Lt p A = Lt p (letter i) * scale p.t S + letter i * Lt p S := by
        dsimp only [A]
        rw [Lt_add, Lt_one, zero_add, Lt_mul]
      rw [h1, Lt_letter, Lt_shift_Cmal]
      dsimp only [S, Tuning.shift]
      simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
        neg_mul, mul_one, mul_assoc, smul_add, smul_neg, smul_smul]
      module
    have hprod : Lt p A * scale p.t T =
        Lt p (letter i) + (p.s * p.a) • (A * (Yall q * scale p.t T)) -
          p.s • (A * (T * scale p.t W * scale p.t T)) := by
      have hAT_W : letter i * scale p.t W * scale p.t T = A * (T * scale p.t W * scale p.t T) := by
        rw [← hAT]; simp only [mul_assoc]
      rw [hLtA, add_mul]
      have hleft :
          (- ((p.s * p.a) • (Yall q * letter i)) + p.s • (letter i * letter i)) * p.shift S *
              scale p.t T =
            Lt p (letter i) + (p.s * p.a) • (Yall q * scale p.t T) -
              p.s • (letter i * scale p.t T) := by
        calc (- ((p.s * p.a) • (Yall q * letter i)) + p.s • (letter i * letter i)) * p.shift S *
                scale p.t T
            = - ((p.s * p.a) • (Yall q * (letter i * p.shift S * scale p.t T))) +
                p.s • (letter i * (letter i * p.shift S * scale p.t T)) := by
              simp only [add_mul, smul_mul_assoc, neg_mul, mul_assoc]
          _ = - ((p.s * p.a) • (Yall q * (p.t • letter i - scale p.t T))) +
                p.s • (letter i * (p.t • letter i - scale p.t T)) := by
              rw [hshT]
          _ = Lt p (letter i) + (p.s * p.a) • (Yall q * scale p.t T) -
                p.s • (letter i * scale p.t T) := by
              rw [Lt_letter]
              simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
              module
      rw [hleft]
      have hright :
          letter i * (p.s • (1 : Series (Fin q)) - p.s • scale p.t W +
              (p.s * p.a) • (S * Yall q)) * scale p.t T =
            p.s • (letter i * scale p.t T) - p.s • (A * (T * scale p.t W * scale p.t T)) +
              (p.s * p.a) • ((letter i * S) * (Yall q * scale p.t T)) := by
        rw [← hAT_W]
        simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
          mul_one, mul_assoc]
      rw [hright]
      dsimp only [A]
      simp only [add_mul, one_mul, mul_assoc, smul_add]
      abel
    have heq0 : Lt p (letter i) = Lt p A * scale p.t T + A * Lt p T := by
      conv_lhs => rw [← hAT]
      exact Lt_mul p A T
    rw [hprod] at heq0
    have hA_Lt : A * Lt p T =
        A * (- ((p.s * p.a) • (Yall q * scale p.t T)) +
          p.s • (T * scale p.t W * scale p.t T)) := by
      have hcancel :
          (p.s * p.a) • (A * (Yall q * scale p.t T)) -
            p.s • (A * (T * scale p.t W * scale p.t T)) + A * Lt p T = 0 := by
        calc _ = (Lt p (letter i) + (p.s * p.a) • (A * (Yall q * scale p.t T)) -
                  p.s • (A * (T * scale p.t W * scale p.t T)) + A * Lt p T) -
                  Lt p (letter i) := by abel
          _ = 0 := by rw [← heq0, sub_self]
      calc A * Lt p T
          = ((p.s * p.a) • (A * (Yall q * scale p.t T)) -
              p.s • (A * (T * scale p.t W * scale p.t T)) + A * Lt p T) -
            (p.s * p.a) • (A * (Yall q * scale p.t T)) +
            p.s • (A * (T * scale p.t W * scale p.t T)) := by abel
        _ = A * (- ((p.s * p.a) • (Yall q * scale p.t T)) +
              p.s • (T * scale p.t W * scale p.t T)) := by
            rw [hcancel]
            simp only [zero_sub, mul_add, mul_neg, mul_smul_comm]
    have hLtT1 : Lt p T =
        - ((p.s * p.a) • (Yall q * scale p.t T)) + p.s • (T * scale p.t W * scale p.t T) := by
      have h := congrArg (fun z => A⁻¹ * z) hA_Lt
      rwa [inv_mul_cancel hA0, inv_mul_cancel hA0] at h
    have hTWT : p.s • (T * scale p.t W * scale p.t T) =
        p.t⁻¹ • scale p.t T - T := by
      have hiW : p.s • (letter i * scale p.t W) =
          p.t⁻¹ • (A - (1 + letter i * p.shift S)) := by
        have h1 : A - (1 + letter i * p.shift S) = letter i * (S - p.shift S) := by
          dsimp only [A]; noncomm_ring
        rw [h1, hdiffS, mul_smul_comm, smul_smul]
        have hpt : p.t⁻¹ * (p.s * p.t) = p.s := by field_simp [p.tn]
        rw [hpt]
      calc p.s • (T * scale p.t W * scale p.t T)
          = A⁻¹ * (p.s • (letter i * scale p.t W)) * scale p.t T := by
              dsimp only [T, Tuning.term, A]
              simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = p.t⁻¹ • (A⁻¹ * (A - (1 + letter i * p.shift S)) * scale p.t T) := by
              rw [hiW]
              simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = p.t⁻¹ • (A⁻¹ * (A * scale p.t T) -
              A⁻¹ * ((1 + letter i * p.shift S) * scale p.t T)) := by
              simp only [mul_sub, sub_mul, mul_assoc]
        _ = p.t⁻¹ • scale p.t T - T := by
              rw [inv_mul_cancel hA0, hscAT, mul_smul_comm, smul_sub, smul_smul,
                inv_mul_cancel₀ p.tn, one_smul]
              rfl
    rw [hLtT1, hTWT]
    simp only [sub_mul, one_mul, smul_mul_assoc]
    abel
  set E := (scale p.t U - U) - (p.s * p.a) • ∑ i : Fin q, Tuning.term (letter i) S
  suffices hE0 : E = 0 by
    have h : scale p.t U - U = (p.s * p.a) • ∑ i : Fin q, Tuning.term (letter i) S :=
      sub_eq_zero.mp hE0
    rw [← scale_inv p.t hW0]
    calc scale p.t U
        = (scale p.t U - U) + U := by abel
      _ = U + (p.s * p.a) • ∑ i : Fin q, Tuning.term (letter i) S := by
            rw [h, add_comm]
  have hLt_E :
      Lt p E =
        (p.t⁻¹ • (1 : Series (Fin q)) - (p.s * p.a) • Yall q) * scale p.t E - E := by
    dsimp only [E]
    rw [Lt_sub, Lt_smul, Lt_sum, hLt_dU]
    simp_rw [hLt_T]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum]
    simp only [map_sub, scale_smul, map_sum, mul_sub, mul_smul_comm, smul_sub]
    abel
  have hE_nil : cf E [] = 0 := by
    have hU_nil : cf U [] = 1 := cf_inv_nil hW0
    simp [E, hU_nil]
  have hE_single (j : Fin q) : cf E [j] = 0 := by
    have hU_nil : cf U [] = 1 := cf_inv_nil hW0
    have hUj : cf U [j] = - p.a := by
      have h0 : cf (W * U) [j] = 0 := by rw [hWU]; simp
      rw [cf_mul_cons, hW0, one_mul, cf_mul_nil, cf_tail, cf_Wmal_single, hU_nil, mul_one] at h0
      linarith
    have hTj (i : Fin q) : cf (Tuning.term (letter i) S) [j] = if j = i then 1 else 0 := by
      unfold Tuning.term
      have h1 : cf ((1 : Series (Fin q)) + letter i * S) [] = 1 := by simp
      rw [cf_mul_cons, cf_inv_nil h1, one_mul, cf_mul_nil, letter_nil, mul_zero, add_zero,
        cf_letter]
      rcases eq_or_ne j i with rfl | hne <;> simp [*]
    simp only [E, cf_sub, cf_scale, List.length_singleton, pow_one, cf_smul, cf_sum, hUj, hTj,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    unfold Tuning.s
    ring
  have hE_deg : ∀ (n : ℕ) (w : List (Fin q)), w.length = n → cf E w = 0 := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have : w = [] := List.eq_nil_of_length_eq_zero hw
      rw [this, hE_nil]
    | succ m ih =>
      rcases m with _ | d
      · intro w hw
        rcases w with _ | ⟨j, _ | _⟩
        · simp at hw
        · exact hE_single j
        · simp at hw
      · intro w hw
        have hLt0 : cf (Lt p E) w = 0 :=
          cf_Lt_eq_zero_of_deg_zero p (fun u hu => ih u hu) hw
        rw [hLt_E] at hLt0
        rcases w with _ | ⟨a, v⟩
        · simp at hw
        · have hv : v.length = d + 1 := by simpa using hw
          have hEv : cf E v = 0 := ih v hv
          have hYE : cf (Yall q * scale p.t E) (a :: v) = 0 := by
            rw [cf_mul_cons, cf_Yall_nil, zero_mul, zero_add, tail_Yall, one_mul,
              cf_scale, hEv, mul_zero]
          have h1E : cf ((p.t⁻¹ • (1 : Series (Fin q))) * scale p.t E) (a :: v) =
              p.t ^ (d + 1) * cf E (a :: v) := by
            rw [smul_mul_assoc, one_mul, cf_smul, cf_scale, List.length_cons, hv, pow_succ']
            field_simp [p.tn]
          have hcalc : cf ((p.t⁻¹ • (1 : Series (Fin q)) - (p.s * p.a) • Yall q) *
              scale p.t E - E) (a :: v) = (p.t ^ (d + 1) - 1) * cf E (a :: v) := by
            rw [sub_mul, cf_sub, cf_sub, h1E, smul_mul_assoc, cf_smul, hYE, mul_zero, sub_zero]
            ring
          rw [hcalc] at hLt0
          have hne : p.t ^ (d + 1) - 1 ≠ 0 :=
            sub_ne_zero.mpr (p.pow_lt (Nat.succ_pos d)).ne
          exact (mul_eq_zero.mp hLt0).resolve_left hne
  ext w
  exact hE_deg w.length w rfl

end SkewDerivation

section MallowsFactorization

/-- Degree multiplier `φ_{k, t}(n) = [k]_t^{-(n + 1)} [n + k choose k - 1]_t` relating the
canonical interval series `C` to `mallowsColoring q t` under Mallows `k`-dependent tuning. -/
def phi (k : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  (qInt k t)⁻¹ ^ (n + 1) * qBinom t (n + k) (k - 1)

@[simp] theorem phi_zero {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 < t) :
    phi k t 0 = 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold phi
  simp only [zero_add, pow_one, Nat.add_sub_cancel]
  have h1 := qBinom_mul_qFac t (r := k' + 1) (s := k') (by omega)
  rw [Nat.add_sub_cancel_left] at h1
  have hfac1 : qFac t 1 = 1 := by simp [qFac]
  rw [hfac1, mul_one] at h1
  have hfk : qFac t k' ≠ 0 := (qFac_pos ht0 k').ne'
  have hqb : qBinom t (k' + 1) k' = qInt (k' + 1) t := by
    apply mul_right_cancel₀ hfk
    rw [h1, mul_comm]
    rfl
  rw [hqb]
  exact inv_mul_cancel₀ (qInt_pos (Nat.succ_pos k') ht0).ne'

/-- Under the Mallows `k`-dependent tuning equation, `cf C w = phi k p.t w.length * mallowsColoring q p.t w`. -/
theorem cf_solves_mallows {k q : ℕ} (hk : 1 ≤ k) (_hq : 3 ≤ q)
    (p : Tuning q)
    (htune : (q : ℝ) * p.t * qInt k p.t = (1 + p.t) * qInt (k + 1) p.t)
    {C : Series (Fin q)} (hc : p.Solves letter C) (w : List (Fin q)) :
    cf C w = phi k p.t w.length * mallowsColoring q p.t w := by
  have hCeq : C = Cmal p := p.unique p.alphabet hc (solves_Cmal p)
  rw [hCeq]
  set n := w.length
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold Cmal Wmal mallowsColoring phi
  simp only [cf_make, Nat.add_sub_cancel]
  change buildingNumber p.t w / (qFac p.t n * p.a⁻¹ ^ n) / qInt (n + 1) p.t =
    (qInt (k' + 1) p.t)⁻¹ ^ (n + 1) * qBinom p.t (n + (k' + 1)) k' *
      (buildingNumber p.t w / mallowsPartition q p.t n)
  rw [mallowsPartition_tuned p.pos htune n]
  have hqk : qInt (k' + 1) p.t ≠ 0 := (qInt_pos (Nat.succ_pos k') p.pos).ne'
  have hqk1 : qInt (k' + 1 + 1) p.t ≠ 0 := (qInt_pos (Nat.succ_pos _) p.pos).ne'
  have hqn1 : qInt (n + 1) p.t ≠ 0 := (qInt_pos (Nat.succ_pos n) p.pos).ne'
  have hfn : qFac p.t n ≠ 0 := (qFac_pos p.pos n).ne'
  have hfk' : qFac p.t k' ≠ 0 := (qFac_pos p.pos k').ne'
  have han : p.a ≠ 0 := p.an
  have hainv : p.a⁻¹ ≠ 0 := inv_ne_zero han
  have hratio_q : (q : ℝ) / qInt (k' + 1 + 1) p.t = p.a⁻¹ * (qInt (k' + 1) p.t)⁻¹ := by
    unfold Tuning.a
    have hpt : p.t ≠ 0 := p.tn
    have h1t : 1 + p.t ≠ 0 := (add_pos one_pos p.pos).ne'
    field_simp [hqk, hqk1, hpt, h1t]
    linear_combination htune
  have hqb_rel :
      qBinom p.t (k' + 1 + n) (k' + 1) * qInt (k' + 1) p.t =
        qBinom p.t (n + (k' + 1)) k' * qInt (n + 1) p.t := by
    apply mul_right_cancel₀ (mul_ne_zero hfk' hfn)
    have h1 := qBinom_mul_qFac p.t (r := k' + 1 + n) (s := k' + 1) (by omega)
    rw [Nat.add_sub_cancel_left] at h1
    have h2 := qBinom_mul_qFac p.t (r := n + (k' + 1)) (s := k') (by omega)
    rw [show n + (k' + 1) - k' = n + 1 by omega] at h2
    calc qBinom p.t (k' + 1 + n) (k' + 1) * qInt (k' + 1) p.t * (qFac p.t k' * qFac p.t n)
        = qBinom p.t (k' + 1 + n) (k' + 1) * (qFac p.t k' * qInt (k' + 1) p.t) * qFac p.t n := by
            ring
      _ = qFac p.t (k' + 1 + n) := h1
      _ = qFac p.t (n + (k' + 1)) := by congr 1; omega
      _ = qBinom p.t (n + (k' + 1)) k' * qFac p.t k' * (qFac p.t n * qInt (n + 1) p.t) :=
            h2.symm
      _ = qBinom p.t (n + (k' + 1)) k' * qInt (n + 1) p.t * (qFac p.t k' * qFac p.t n) := by
            ring
  have hqb_pos : 0 < qBinom p.t (k' + 1 + n) (k' + 1) := by
    have h1 := qBinom_mul_qFac p.t (r := k' + 1 + n) (s := k' + 1) (by omega)
    rw [Nat.add_sub_cancel_left] at h1
    have hp1 := qFac_pos p.pos (k' + 1 + n)
    rw [← h1] at hp1
    have hp2 := mul_pos (qFac_pos p.pos (k' + 1)) (qFac_pos p.pos n)
    rw [mul_assoc] at hp1
    exact pos_of_mul_pos_left hp1 hp2.le
  have hqb_ne : qBinom p.t (k' + 1 + n) (k' + 1) ≠ 0 := hqb_pos.ne'
  rw [hratio_q, mul_pow]
  have hainv_pow : p.a⁻¹ ^ n ≠ 0 := pow_ne_zero n hainv
  have hqk_inv_pow : (qInt (k' + 1) p.t)⁻¹ ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hqk)
  rw [pow_succ]
  field_simp [hfn, hainv_pow, hqn1, hqk_inv_pow, hqb_ne, hqk]
  linear_combination (buildingNumber p.t w) * hqb_rel

/-- Shifted-prefix Mallows series `u ↦ P^{col}_{t, q}(x ++ u)`. -/
private def mPref (q : ℕ) (t : ℝ) (x : List (Fin q)) : Series (Fin q) :=
  make fun u => mallowsColoring q t (x ++ u)

private theorem mPref_nil (q : ℕ) (t : ℝ) :
    mPref q t [] = make (mallowsColoring q t) := rfl

private theorem tail_mPref (q : ℕ) (t : ℝ) (x : List (Fin q)) (c : Fin q) :
    tail c (mPref q t x) = mPref q t (x ++ [c]) := by
  ext u
  simp [mPref, List.append_assoc]

private theorem expand_mPref_nil (q : ℕ) (t : ℝ) (x : List (Fin q)) :
    cf (expand (mPref q t x)) [] = mallowsColoring q t x := by
  simp [expand, mPref]

private theorem expand_mPref_some_cons (q : ℕ) (t : ℝ) (x : List (Fin q))
    (c : Fin q) (w : List (Option (Fin q))) :
    cf (expand (mPref q t x)) (some c :: w) =
      cf (expand (mPref q t (x ++ [c]))) w := by
  simp [expand, subst_cons, choices, tail_mPref]

private theorem expand_mPref_none_cons (q : ℕ) (t : ℝ) (x : List (Fin q))
    (w : List (Option (Fin q))) :
    cf (expand (mPref q t x)) (none :: w) =
      ∑ c : Fin q, cf (expand (mPref q t (x ++ [c]))) w := by
  simp [expand, subst_cons, choices, tail_mPref]

private theorem sum_mPref_single {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (∑ c : Fin q, mPref q t [c]) = make (mallowsColoring q t) := by
  ext u
  simp [mPref, sum_mallowsColoring_cons hq ht0 ht1 u]

theorem cf_expand_mallows_none_cons {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (w : List (Option (Fin q))) :
    cf (expand (make (mallowsColoring q t))) (none :: w) =
      cf (expand (make (mallowsColoring q t))) w := by
  rw [← mPref_nil q t, expand_mPref_none_cons]
  simp only [List.nil_append]
  rw [← cf_sum, ← map_sum, sum_mPref_single hq ht0 ht1, mPref_nil]

theorem cf_expand_mallows_replicate_left {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (m : ℕ) (w : List (Option (Fin q))) :
    cf (expand (make (mallowsColoring q t))) (List.replicate m none ++ w) =
      cf (expand (make (mallowsColoring q t))) w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, cf_expand_mallows_none_cons hq ht0 ht1, ih]

private theorem expand_mPref_snoc_none {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (x : List (Fin q)) (w : List (Option (Fin q))) :
    cf (expand (mPref q t x)) (w ++ [none]) = cf (expand (mPref q t x)) w := by
  induction w generalizing x with
  | nil =>
    rw [List.nil_append, expand_mPref_none_cons, expand_mPref_nil]
    simp_rw [expand_mPref_nil]
    exact sum_mallowsColoring_snoc hq ht0 ht1 x
  | cons o v ih =>
    rcases o with _ | c
    · rw [List.cons_append, expand_mPref_none_cons, expand_mPref_none_cons]
      exact Finset.sum_congr rfl fun c _ => ih (x ++ [c])
    · rw [List.cons_append, expand_mPref_some_cons, expand_mPref_some_cons, ih (x ++ [c])]

private theorem expand_mPref_replicate_only {q : ℕ} (hq : 3 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (x : List (Fin q)) (m : ℕ) :
    cf (expand (mPref q t x)) (List.replicate m none) = mallowsColoring q t x := by
  induction m with
  | zero => exact expand_mPref_nil q t x
  | succ m ih =>
    have hrep : List.replicate (m + 1) (none : Option (Fin q)) =
        List.replicate m none ++ [none] :=
      List.replicate_succ'
    rw [hrep, expand_mPref_snoc_none hq ht0 ht1, ih]

theorem cf_expand_mallows_replicate_right {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (w : List (Option (Fin q))) (m : ℕ) :
    cf (expand (make (mallowsColoring q t))) (w ++ List.replicate m none) =
      cf (expand (make (mallowsColoring q t))) w := by
  rw [← mPref_nil q t]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, expand_mPref_snoc_none hq ht0 ht1, ih]

private theorem expand_mPref_replicate_append (q : ℕ) (t : ℝ) :
    ∀ (g : ℕ) (x : List (Fin q)) (v : List (Option (Fin q))),
      cf (expand (mPref q t x)) (List.replicate g none ++ v) =
        ∑ a : Fin g → Fin q, cf (expand (mPref q t (x ++ List.ofFn a))) v
  | 0, x, v => by
    rw [Fintype.sum_unique]
    simp
  | g + 1, x, v => by
    rw [List.replicate_succ, List.cons_append, expand_mPref_none_cons]
    simp_rw [expand_mPref_replicate_append q t g]
    let e : Fin q × (Fin g → Fin q) ≃ (Fin (g + 1) → Fin q) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => Fin.cons_self_tail f }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    have hcons : (x ++ [c]) ++ List.ofFn b = x ++ List.ofFn (e (c, b)) := by
      simp [e, List.append_assoc]
    rw [hcons]

private theorem expand_mPref_k_gap_left {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (htune : (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t)
    (x : List (Fin q)) (v : List (Option (Fin q))) :
    cf (expand (mPref q t x)) (List.replicate k none ++ v) =
      mallowsColoring q t x * cf (expand (make (mallowsColoring q t))) v := by
  rw [expand_mPref_replicate_append, ← cf_sum, ← map_sum]
  have hser : (∑ a : Fin k → Fin q, mPref q t (x ++ List.ofFn a)) =
      mallowsColoring q t x • make (mallowsColoring q t) := by
    ext y
    simp only [cf_sum, mPref, cf_make, cf_smul]
    exact sum_mallowsColoring_k_gap hk hq ht0 ht1 htune x y
  rw [hser]
  unfold expand
  rw [subst_smul, cf_smul]

theorem cf_expand_mallows_k_gap {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (htune : (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t)
    (w₁ w₂ : List (Option (Fin q))) :
    cf (expand (make (mallowsColoring q t))) (w₁ ++ List.replicate k none ++ w₂) =
      cf (expand (make (mallowsColoring q t))) w₁ *
        cf (expand (make (mallowsColoring q t))) w₂ := by
  suffices h : ∀ (x : List (Fin q)) (u : List (Option (Fin q))),
      cf (expand (mPref q t x)) (u ++ List.replicate k none ++ w₂) =
        cf (expand (mPref q t x)) u * cf (expand (make (mallowsColoring q t))) w₂ by
    simpa [mPref_nil] using h [] w₁
  intro x u
  induction u generalizing x with
  | nil =>
    rw [List.nil_append, expand_mPref_nil]
    exact expand_mPref_k_gap_left hk hq ht0 ht1 htune x w₂
  | cons o v ih =>
    rcases o with _ | c
    · simp only [List.cons_append, expand_mPref_none_cons, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => ih (x ++ [c])
    · simp only [List.cons_append, expand_mPref_some_cons]
      exact ih (x ++ [c])

theorem cf_expand_solves_mallows {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    (p : Tuning q)
    (htune : (q : ℝ) * p.t * qInt k p.t = (1 + p.t) * qInt (k + 1) p.t)
    {C : Series (Fin q)} (hc : p.Solves letter C) (w : List (Option (Fin q))) :
    cf (expand C) w =
      phi k p.t w.length * cf (expand (make (mallowsColoring q p.t))) w := by
  have hdeg : C = degrees (phi k p.t) (make (mallowsColoring q p.t)) := by
    ext u
    exact cf_solves_mallows hk hq p htune hc u
  rw [hdeg]
  exact read_degrees (choices true) (phi k p.t) w (make (mallowsColoring q p.t))

/-- Untranslated expanded interval series `Chat C := trans (-letter none) (expand C)`. -/
def Chat {q : ℕ} (C : Series (Fin q)) : Series (Option (Fin q)) :=
  Tuning.trans (- letter none) (expand C)

@[simp] theorem cf_Chat_nil {q : ℕ} {C : Series (Fin q)} (hC : cf C [] = 1) :
    cf (Chat C) [] = 1 := by
  unfold Chat
  have hny : cf (- letter (none : Option (Fin q))) [] = 0 := by simp
  rw [Tuning.trans_nil hny]
  simpa [expand] using hC

theorem expand_eq_trans_Chat {q : ℕ} (C : Series (Fin q)) :
    expand C = Tuning.trans (letter none) (Chat C) :=
  (Tuning.trans_neg_cancel (letter_nil none) (expand C)).symm

theorem Chat_eq_sub {q : ℕ} (C : Series (Fin q)) :
    Chat C = expand C - expand C * (letter none * Chat C) := by
  have hny : cf (- letter (none : Option (Fin q))) [] = 0 := by simp
  have h := Tuning.trans_eq hny (expand C)
  change Chat C = expand C + expand C * (- letter none) * Chat C at h
  conv_lhs => rw [h]
  noncomm_ring

private def αChatAux {q : ℕ} (k : ℕ) (t : ℝ) (C : Series (Fin q)) (L b : ℕ) (a : ℕ) : ℝ :=
  phi k t (a + L + b) -
    (∑ m : Fin a,
      have : a - 1 - m.val < a := by
        have := m.isLt
        omega
      phi k t m.val * αChatAux k t C L b (a - 1 - m.val)) -
    (∑ r ∈ Finset.range b,
      phi k t (a + L + r) * cf (Chat C) (List.replicate (b - 1 - r) none))
termination_by a

/-- **Property C2**: on any single-block word `none^a ++ u.map some ++ none^b`, `cf (Chat C)` is
proportional to `mallowsColoring q p.t u` with a coefficient depending only on `(a, |u|, b)`. -/
theorem Chat_single_block {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    (p : Tuning q)
    (htune : (q : ℝ) * p.t * qInt k p.t = (1 + p.t) * qInt (k + 1) p.t)
    {C : Series (Fin q)} (hc : p.Solves letter C) :
    ∃ αChat : ℕ → ℕ → ℕ → ℝ,
      ∀ (a b : ℕ) (u : List (Fin q)),
        cf (Chat C) (List.replicate a none ++ u.map some ++ List.replicate b none) =
          αChat a u.length b * mallowsColoring q p.t u := by
  refine ⟨fun a L b => αChatAux k p.t C L b a, fun a b u => ?_⟩
  induction a using Nat.strong_induction_on with
  | h a ih =>
    set L := u.length
    set W := List.replicate a (none : Option (Fin q)) ++ u.map some ++ List.replicate b none
    have hWlen : W.length = a + L + b := by simp [W, L]; omega
    have hexpW : cf (expand C) W = phi k p.t (a + L + b) * mallowsColoring q p.t u := by
      rw [cf_expand_solves_mallows hk hq p htune hc W, hWlen]
      congr 1
      dsimp only [W]
      rw [List.append_assoc, cf_expand_mallows_replicate_left hq p.pos p.lt,
        cf_expand_mallows_replicate_right hq p.pos p.lt, expand, subst_map]
      rfl
    conv_lhs => rw [Chat_eq_sub C]
    rw [cf_sub, hexpW, cf_mul, hWlen, Finset.sum_range_succ]
    have hlast0 : cf (expand C) (W.take (a + L + b)) *
        cf (letter none * Chat C) (W.drop (a + L + b)) = 0 := by
      rw [← hWlen, List.drop_length]
      simp
    rw [hlast0, add_zero, Finset.sum_range_add, Finset.sum_range_add]
    have hs1 :
        ∑ m ∈ Finset.range a,
          cf (expand C) (W.take m) * cf (letter none * Chat C) (W.drop m) =
        (∑ m : Fin a, phi k p.t m.val * αChatAux k p.t C L b (a - 1 - m.val)) *
          mallowsColoring q p.t u := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun m => cf (expand C) (W.take m) * cf (letter none * Chat C) (W.drop m)),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmlt : m.val < a := m.isLt
      have hle_m : m.val ≤ (List.replicate a (none : Option (Fin q))).length := by
        rw [List.length_replicate]; exact hmlt.le
      have htake : W.take m.val = List.replicate m.val none := by
        dsimp only [W]
        rw [List.append_assoc, List.take_append_of_le_length hle_m,
          List.take_replicate, Nat.min_eq_left hmlt.le]
      have hdrop : W.drop m.val =
          none :: (List.replicate (a - 1 - m.val) none ++ u.map some ++ List.replicate b none) := by
        dsimp only [W]
        rw [List.append_assoc, List.drop_append_of_le_length hle_m,
          List.drop_replicate]
        have hrep : a - m.val = (a - 1 - m.val) + 1 := by omega
        rw [hrep, List.replicate_succ, List.cons_append, List.append_assoc]
      have hexp_m : cf (expand C) (List.replicate m.val none) = phi k p.t m.val := by
        rw [cf_expand_solves_mallows hk hq p htune hc, List.length_replicate]
        have hm1 : cf (expand (make (mallowsColoring q p.t))) (List.replicate m.val none) = 1 := by
          simpa [expand] using cf_expand_mallows_replicate_left hq p.pos p.lt m.val []
        rw [hm1, mul_one]
      rw [htake, hdrop, hexp_m, cf_letter_mul]
      simp only [↓reduceIte]
      rw [ih (a - 1 - m.val) (by omega)]
      ring
    have hs2 :
        ∑ j ∈ Finset.range L,
          cf (expand C) (W.take (a + j)) * cf (letter none * Chat C) (W.drop (a + j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < u.length := Finset.mem_range.mp hj
      have hge_a : (List.replicate a (none : Option (Fin q))).length ≤ a + j := by
        rw [List.length_replicate]; omega
      have hle_j : j ≤ (u.map some).length := by rw [List.length_map]; exact hjlt.le
      have hdrop : W.drop (a + j) =
          some (u[j]'hjlt) :: ((u.drop (j + 1)).map some ++ List.replicate b none) := by
        dsimp only [W]
        rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hge_a, List.nil_append,
          show a + j - (List.replicate a (none : Option (Fin q))).length = j by simp,
          List.drop_append_of_le_length hle_j, ← List.map_drop]
        have hu_cons : u.drop j = u[j]'hjlt :: u.drop (j + 1) :=
          List.drop_eq_getElem_cons hjlt
        rw [hu_cons, List.map_cons, List.cons_append]
      rw [hdrop, cf_letter_mul]
      simp
    have hs3 :
        ∑ r ∈ Finset.range b,
          cf (expand C) (W.take (a + L + r)) *
            cf (letter none * Chat C) (W.drop (a + L + r)) =
        (∑ r ∈ Finset.range b,
          phi k p.t (a + L + r) * cf (Chat C) (List.replicate (b - 1 - r) none)) *
            mallowsColoring q p.t u := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrlt : r < b := Finset.mem_range.mp hr
      have hge_au : (List.replicate a (none : Option (Fin q)) ++ u.map some).length ≤
          a + L + r := by
        simp only [List.length_append, List.length_replicate, List.length_map]; omega
      have hsub_au :
          a + L + r - (List.replicate a (none : Option (Fin q)) ++ u.map some).length = r := by
        simp only [List.length_append, List.length_replicate, List.length_map]; omega
      have htake : W.take (a + L + r) =
          List.replicate a none ++ u.map some ++ List.replicate r none := by
        dsimp only [W]
        rw [List.take_append, List.take_of_length_le hge_au, hsub_au,
          List.take_replicate, Nat.min_eq_left hrlt.le]
      have hdrop : W.drop (a + L + r) = none :: List.replicate (b - 1 - r) none := by
        dsimp only [W]
        rw [List.drop_append, List.drop_eq_nil_of_le hge_au, List.nil_append, hsub_au,
          List.drop_replicate, show b - r = (b - 1 - r) + 1 by omega, List.replicate_succ]
      have hexp_r : cf (expand C) (List.replicate a none ++ u.map some ++ List.replicate r none) =
          phi k p.t (a + L + r) * mallowsColoring q p.t u := by
        rw [cf_expand_solves_mallows hk hq p htune hc]
        have hlr : (List.replicate a (none : Option (Fin q)) ++ u.map some ++
            List.replicate r none).length = a + L + r := by simp [L]; omega
        rw [hlr]
        congr 1
        rw [List.append_assoc, cf_expand_mallows_replicate_left hq p.pos p.lt,
          cf_expand_mallows_replicate_right hq p.pos p.lt, expand, subst_map]
        rfl
      rw [htake, hdrop, hexp_r, cf_letter_mul]
      simp only [↓reduceIte]
      ring
    rw [hs1, hs2, add_zero, hs3]
    conv_rhs => unfold αChatAux
    ring

private def polyProd (k : ℕ) (t : ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | _ + 1, 0 => 1
  | s + 1, n + 1 =>
      polyProd k t s (n + 1) - (t ^ s / qInt k t) * polyProd k t s n

private theorem polyProd_zero_right (k : ℕ) (t : ℝ) (s : ℕ) :
    polyProd k t s 0 = 1 := by
  cases s <;> simp [polyProd]

private theorem polyProd_eq_zero_of_lt (k : ℕ) (t : ℝ) :
    ∀ {s n : ℕ}, s < n → polyProd k t s n = 0
  | 0, n + 1, _ => by simp [polyProd]
  | s + 1, n + 1, h => by
    rw [polyProd, polyProd_eq_zero_of_lt k t (by omega : s < n + 1),
      polyProd_eq_zero_of_lt k t (by omega : s < n)]
    ring

private def gSeq (k : ℕ) (t : ℝ) (s n : ℕ) : ℝ :=
  (qInt k t)⁻¹ ^ n * qBinom t (n + s) s

private theorem gSeq_zero_right (k : ℕ) (t : ℝ) (s : ℕ) :
    gSeq k t s 0 = 1 := by
  simp [gSeq]

private theorem polyProd_conv_gSeq {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 < t) :
    ∀ (s N : ℕ),
      (∑ r ∈ Finset.range (N + 1),
        polyProd k t (s + 1) r * gSeq k t s (N - r)) =
      if N = 0 then 1 else 0
  | s, 0 => by
    simp [polyProd_zero_right, gSeq_zero_right]
  | 0, m + 1 => by
    have hqk : qInt k t ≠ 0 := (qInt_pos (by omega) ht0).ne'
    rw [Finset.sum_range_succ', polyProd_zero_right, one_mul, Nat.sub_zero,
      Finset.sum_range_succ']
    have h1 : polyProd k t 1 1 = - (1 / qInt k t) := by
      simp [polyProd]
    have hrest : ∑ x ∈ Finset.range m,
        polyProd k t 1 (x + 1 + 1) * gSeq k t 0 (m + 1 - (x + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [polyProd_eq_zero_of_lt k t (by omega : 1 < x + 1 + 1), zero_mul]
    rw [hrest, zero_add, show (0 + 1 : ℕ) = 1 from rfl, h1,
      show m + 1 - 1 = m by omega]
    simp only [gSeq, qBinom, mul_one, pow_succ, Nat.succ_ne_zero, ↓reduceIte]
    field_simp [hqk]
    ring
  | s + 1, m + 1 => by
    have hqk : qInt k t ≠ 0 := (qInt_pos (by omega) ht0).ne'
    have hstep_g (n : ℕ) :
        gSeq k t (s + 1) (n + 1) - (t ^ (s + 1) / qInt k t) * gSeq k t (s + 1) n =
          gSeq k t s (n + 1) := by
      unfold gSeq
      have hdp := qBinom_dual_pascal ht0 n (k := s + 1) (by omega)
      rw [Nat.add_sub_cancel] at hdp
      rw [hdp, pow_succ, show n + 1 + s = n + (s + 1) by omega]
      field_simp [hqk]
      ring
    have hih := polyProd_conv_gSeq hk ht0 s (m + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hih ⊢
    rw [← hih]
    rw [Finset.sum_range_succ', polyProd_zero_right, one_mul, Nat.sub_zero]
    have hsplit :
        ∑ r ∈ Finset.range (m + 1),
          polyProd k t (s + 2) (r + 1) * gSeq k t (s + 1) (m + 1 - (r + 1)) =
        (∑ r ∈ Finset.range (m + 1),
          polyProd k t (s + 1) (r + 1) * gSeq k t (s + 1) (m - r)) -
        (t ^ (s + 1) / qInt k t) *
          ∑ r ∈ Finset.range (m + 1),
            polyProd k t (s + 1) r * gSeq k t (s + 1) (m - r) := by
      calc _ = ∑ r ∈ Finset.range (m + 1),
                (polyProd k t (s + 1) (r + 1) * gSeq k t (s + 1) (m - r) -
                  (t ^ (s + 1) / qInt k t) *
                    (polyProd k t (s + 1) r * gSeq k t (s + 1) (m - r))) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [show m + 1 - (r + 1) = m - r by omega, polyProd]
              ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit]
    -- Group LHS and RHS by `j ∈ Finset.range (m + 2)` on `polyProd k t (s + 1) j`:
    have hlhs :
        gSeq k t (s + 1) (m + 1) +
          ((∑ r ∈ Finset.range (m + 1),
            polyProd k t (s + 1) (r + 1) * gSeq k t (s + 1) (m - r)) -
          (t ^ (s + 1) / qInt k t) *
            ∑ r ∈ Finset.range (m + 1),
              polyProd k t (s + 1) r * gSeq k t (s + 1) (m - r)) =
        (∑ j ∈ Finset.range (m + 1),
          polyProd k t (s + 1) j *
            (gSeq k t (s + 1) (m - j + 1) -
              (t ^ (s + 1) / qInt k t) * gSeq k t (s + 1) (m - j))) +
          polyProd k t (s + 1) (m + 1) * gSeq k t (s + 1) 0 := by
      have ha :
          gSeq k t (s + 1) (m + 1) +
            ∑ r ∈ Finset.range (m + 1),
              polyProd k t (s + 1) (r + 1) * gSeq k t (s + 1) (m - r) =
          (∑ j ∈ Finset.range (m + 1),
            polyProd k t (s + 1) j * gSeq k t (s + 1) (m - j + 1)) +
            polyProd k t (s + 1) (m + 1) * gSeq k t (s + 1) 0 := by
        have h1 :
            (∑ j ∈ Finset.range (m + 2),
              polyProd k t (s + 1) j * gSeq k t (s + 1) (m + 1 - j)) =
            gSeq k t (s + 1) (m + 1) +
              ∑ r ∈ Finset.range (m + 1),
                polyProd k t (s + 1) (r + 1) * gSeq k t (s + 1) (m - r) := by
          rw [Finset.sum_range_succ', polyProd_zero_right, one_mul, Nat.sub_zero]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [show m + 1 - (r + 1) = m - r by omega]
        have h2 :
            (∑ j ∈ Finset.range (m + 2),
              polyProd k t (s + 1) j * gSeq k t (s + 1) (m + 1 - j)) =
            (∑ j ∈ Finset.range (m + 1),
              polyProd k t (s + 1) j * gSeq k t (s + 1) (m - j + 1)) +
              polyProd k t (s + 1) (m + 1) * gSeq k t (s + 1) 0 := by
          rw [Finset.sum_range_succ, Nat.sub_self]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.mp hj
          rw [show m + 1 - j = m - j + 1 by omega]
        exact h1.symm.trans h2
      have hb :
          (t ^ (s + 1) / qInt k t) *
            ∑ j ∈ Finset.range (m + 1),
              polyProd k t (s + 1) j * gSeq k t (s + 1) (m - j) =
          ∑ j ∈ Finset.range (m + 1),
            polyProd k t (s + 1) j *
              ((t ^ (s + 1) / qInt k t) * gSeq k t (s + 1) (m - j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      calc gSeq k t (s + 1) (m + 1) +
            ((∑ r ∈ Finset.range (m + 1),
              polyProd k t (s + 1) (r + 1) * gSeq k t (s + 1) (m - r)) -
            (t ^ (s + 1) / qInt k t) *
              ∑ r ∈ Finset.range (m + 1),
                polyProd k t (s + 1) r * gSeq k t (s + 1) (m - r))
          = (gSeq k t (s + 1) (m + 1) +
              ∑ r ∈ Finset.range (m + 1),
                polyProd k t (s + 1) (r + 1) * gSeq k t (s + 1) (m - r)) -
            (t ^ (s + 1) / qInt k t) *
              ∑ r ∈ Finset.range (m + 1),
                polyProd k t (s + 1) r * gSeq k t (s + 1) (m - r) := by ring
        _ = ((∑ j ∈ Finset.range (m + 1),
              polyProd k t (s + 1) j * gSeq k t (s + 1) (m - j + 1)) -
            ∑ j ∈ Finset.range (m + 1),
              polyProd k t (s + 1) j *
                ((t ^ (s + 1) / qInt k t) * gSeq k t (s + 1) (m - j))) +
            polyProd k t (s + 1) (m + 1) * gSeq k t (s + 1) 0 := by
              rw [ha, hb]; ring
        _ = _ := by
              rw [← Finset.sum_sub_distrib]
              congr 1
              refine Finset.sum_congr rfl fun j _ => by ring
    rw [add_comm, hlhs]
    simp_rw [hstep_g, gSeq_zero_right]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, gSeq_zero_right]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [show m + 1 - j = m - j + 1 by omega]

private theorem phi_rec_polyProd {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 < t) (m : ℕ) :
    phi k t m =
      - polyProd k t k (m + 1) -
        ∑ r ∈ Finset.range m, polyProd k t k (r + 1) * phi k t (m - 1 - r) := by
  have hk_eq : (k - 1) + 1 = k := by omega
  have hconv := polyProd_conv_gSeq hk ht0 (k - 1) (m + 1)
  rw [hk_eq] at hconv
  simp only [Nat.succ_ne_zero, ↓reduceIte] at hconv
  rw [Finset.sum_range_succ, Nat.sub_self, gSeq_zero_right, mul_one,
    Finset.sum_range_succ', polyProd_zero_right, one_mul, Nat.sub_zero] at hconv
  have hg_phi (n : ℕ) : gSeq k t (k - 1) (n + 1) = phi k t n := by
    unfold gSeq phi
    rw [show n + 1 + (k - 1) = n + k by omega]
  rw [hg_phi m] at hconv
  have hsum_eq :
      ∑ r ∈ Finset.range m,
        polyProd k t k (r + 1) * gSeq k t (k - 1) (m + 1 - (r + 1)) =
      ∑ r ∈ Finset.range m,
        polyProd k t k (r + 1) * phi k t (m - 1 - r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have := Finset.mem_range.mp hr
    rw [show m + 1 - (r + 1) = (m - 1 - r) + 1 by omega, hg_phi]
  rw [hsum_eq] at hconv
  linarith

private def stepFalse {k : ℕ} (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => if h : i.val + 1 < k then x ⟨i.val + 1, h⟩ else 0

private theorem stepFalse_iter {k : ℕ} :
    ∀ (m : ℕ) (x : Fin k → ℝ) (i : Fin k),
      (stepFalse^[m] x) i = if h : i.val + m < k then x ⟨i.val + m, h⟩ else 0
  | 0, x, i => by simp
  | m + 1, x, i => by
    rw [Function.iterate_succ_apply']
    change (if h : i.val + 1 < k then (stepFalse^[m] x) ⟨i.val + 1, h⟩ else 0) = _
    by_cases h1 : i.val + 1 < k
    · simp only [h1, ↓reduceDIte, stepFalse_iter m x ⟨i.val + 1, h1⟩]
      by_cases h2 : i.val + 1 + m < k
      · have h2' : i.val + (m + 1) < k := by omega
        simp only [h2, h2', ↓reduceDIte]
        have heq : (⟨i.val + 1 + m, h2⟩ : Fin k) = ⟨i.val + (m + 1), h2'⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]
      · have h2' : ¬ (i.val + (m + 1) < k) := by omega
        simp only [h2, h2', ↓reduceDIte]
    · have h2' : ¬ (i.val + (m + 1) < k) := by omega
      simp only [h1, h2', ↓reduceDIte]

private theorem stepFalse_iter_self {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    (stepFalse^[k] x) i = 0 := by
  rw [stepFalse_iter]
  have h : ¬ (i.val + k < k) := by omega
  simp [h]

private def vecTrue {k : ℕ} (hk : 1 ≤ k) (t : ℝ) : ℕ → Fin k → ℝ
  | 0 => fun i => - polyProd k t k (i.val + 1)
  | n + 1 => fun i =>
      stepFalse (vecTrue hk t n) i -
        polyProd k t k (i.val + 1) * vecTrue hk t n ⟨0, hk⟩

private theorem vecTrue_formula {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ∀ (n : ℕ) (i : Fin k),
      vecTrue hk t n i =
        - polyProd k t k (i.val + 1 + n) -
          ∑ r ∈ Finset.range n,
            polyProd k t k (i.val + 1 + r) * vecTrue hk t (n - 1 - r) ⟨0, hk⟩
  | 0, i => by simp [vecTrue]
  | n + 1, i => by
    rw [vecTrue]
    unfold stepFalse
    by_cases h1 : i.val + 1 < k
    · simp only [h1, ↓reduceDIte, vecTrue_formula hk t n ⟨i.val + 1, h1⟩]
      rw [Finset.sum_range_succ']
      simp only [add_zero, Nat.add_sub_cancel, Nat.sub_zero]
      have hsum_eq :
          ∑ r ∈ Finset.range n,
            polyProd k t k ((i.val + 1) + 1 + r) * vecTrue hk t (n - 1 - r) ⟨0, hk⟩ =
          ∑ r ∈ Finset.range n,
            polyProd k t k (i.val + 1 + (r + 1)) * vecTrue hk t (n - (r + 1)) ⟨0, hk⟩ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [show (i.val + 1) + 1 + r = i.val + 1 + (r + 1) by omega,
          show n - (r + 1) = n - 1 - r by omega]
      rw [hsum_eq, show (i.val + 1) + 1 + n = i.val + 1 + (n + 1) by omega]
      ring
    · have hik : i.val + 1 = k := by omega
      simp only [h1, ↓reduceDIte, zero_sub]
      rw [hik, polyProd_eq_zero_of_lt k t (by omega : k < k + (n + 1)), neg_zero, zero_sub,
        Finset.sum_range_succ', add_zero, Nat.add_sub_cancel, Nat.sub_zero]
      have hrest :
          ∑ r ∈ Finset.range n,
            polyProd k t k (k + (r + 1)) * vecTrue hk t (n - (r + 1)) ⟨0, hk⟩ = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [polyProd_eq_zero_of_lt k t (by omega : k < k + (r + 1)), zero_mul]
      rw [hrest, zero_add]

private theorem vecTrue_zero_eq_phi {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 < t) (n : ℕ) :
    vecTrue hk t n ⟨0, hk⟩ = phi k t n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [vecTrue_formula hk t n ⟨0, hk⟩, phi_rec_polyProd hk ht0 n]
    dsimp only
    rw [show 0 + 1 + n = n + 1 by omega]
    have hsum :
        ∑ r ∈ Finset.range n, polyProd k t k (0 + 1 + r) * vecTrue hk t (n - 1 - r) ⟨0, hk⟩ =
          ∑ r ∈ Finset.range n, polyProd k t k (r + 1) * phi k t (n - 1 - r) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrlt : r < n := Finset.mem_range.mp hr
      rw [show 0 + 1 + r = r + 1 by omega, ih (n - 1 - r) (by omega)]
    rw [hsum]

/-- **Property C1**: `Chat C` vanishes on every word containing `k` consecutive `none` letters. -/
theorem Chat_vanish_none_k {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    (p : Tuning q)
    (htune : (q : ℝ) * p.t * qInt k p.t = (1 + p.t) * qInt (k + 1) p.t)
    {C : Series (Fin q)} (hc : p.Solves letter C)
    (v₁ v₂ : List (Option (Fin q))) :
    cf (Chat C) (v₁ ++ List.replicate k none ++ v₂) = 0 := by
  let E (x : List (Fin q)) (i : Fin k) : Series (Option (Fin q)) :=
    degrees (fun n => vecTrue hk p.t n i) (expand (mPref q p.t x))
  let V (x : List (Fin q)) (i : Fin k) : Series (Option (Fin q)) :=
    E x i - E x i * (letter none * Chat C)
  have hE_zero : E [] ⟨0, hk⟩ = expand C := by
    ext w
    simp only [E, degrees, cf_make, vecTrue_zero_eq_phi hk p.pos w.length,
      mPref_nil, cf_expand_solves_mallows hk hq p htune hc w]
  have hV_zero : V [] ⟨0, hk⟩ = Chat C := by
    dsimp only [V]
    rw [hE_zero, ← Chat_eq_sub C]
  have hE_nil (x : List (Fin q)) (i : Fin k) :
      cf (E x i) [] = - polyProd k p.t k (i.val + 1) * mallowsColoring q p.t x := by
    simp [E, degrees, vecTrue, expand_mPref_nil]
  have htail_some (x : List (Fin q)) (i : Fin k) (c : Fin q) :
      tail (some c) (E x i) =
        make (fun u =>
          stepFalse (fun j => cf (E (x ++ [c]) j) u) i -
            polyProd k p.t k (i.val + 1) * cf (E (x ++ [c]) ⟨0, hk⟩) u) := by
    ext u
    simp only [cf_tail, E, degrees, cf_make, List.length_cons,
      expand_mPref_some_cons, vecTrue, stepFalse]
    split_ifs <;> ring
  have htail_none_nil (i : Fin k) :
      tail none (E [] i) =
        make (fun u =>
          stepFalse (fun j => cf (E [] j) u) i -
            polyProd k p.t k (i.val + 1) * cf (expand C) u) := by
    ext u
    have h1 : cf (expand (mPref q p.t [])) (none :: u) =
        cf (expand (mPref q p.t [])) u := by
      simpa only [mPref_nil] using cf_expand_mallows_none_cons hq p.pos p.lt u
    have h2 : cf (E [] ⟨0, hk⟩) u = cf (expand C) u := by rw [hE_zero]
    simp only [cf_tail, E, degrees, cf_make, List.length_cons, h1, vecTrue, stepFalse] at h2 ⊢
    rw [← h2]
    split_ifs <;> ring
  have htail_none (x : List (Fin q)) (i : Fin k) :
      tail none (E x i) =
        ∑ c : Fin q,
          make (fun u =>
            stepFalse (fun j => cf (E (x ++ [c]) j) u) i -
              polyProd k p.t k (i.val + 1) * cf (E (x ++ [c]) ⟨0, hk⟩) u) := by
    ext u
    simp only [cf_tail, cf_sum, E, degrees, cf_make, List.length_cons,
      expand_mPref_none_cons, vecTrue, Finset.mul_sum, stepFalse]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  have hmul_stepFalse (f : Fin k → Series (Option (Fin q))) (g : Series (Option (Fin q)))
      (i : Fin k) (u : List (Option (Fin q))) :
      cf (make (fun z => stepFalse (fun j => cf (f j) z) i) * g) u =
        stepFalse (fun j => cf (f j * g) u) i := by
    unfold stepFalse
    by_cases h1 : i.val + 1 < k
    · simp only [h1, ↓reduceDIte]
      rfl
    · simp only [h1, ↓reduceDIte]
      change cf ((0 : Series (Option (Fin q))) * g) u = 0
      rw [zero_mul, cf_zero]
  have hV_nil_none (i : Fin k) (w : List (Option (Fin q))) :
      cf (V [] i) (none :: w) = stepFalse (fun j => cf (V [] j) w) i := by
    dsimp only [V]
    rw [cf_sub, cf_mul_cons, hE_nil [] i, mallowsColoring_nil, mul_one, cf_letter_mul]
    simp only [↓reduceIte]
    have hEw : cf (E [] i) (none :: w) =
        stepFalse (fun j => cf (E [] j) w) i -
          polyProd k p.t k (i.val + 1) * cf (expand C) w :=
      congrArg (fun s => cf s w) (htail_none_nil i)
    have h_split_t :
        tail none (E [] i) =
          make (fun u => stepFalse (fun j => cf (E [] j) u) i) -
            polyProd k p.t k (i.val + 1) • expand C := by
      ext u
      have hu := congrArg (fun s => cf s u) (htail_none_nil i)
      simpa only [cf_sub, cf_smul, cf_make] using hu
    rw [hEw, h_split_t, sub_mul, smul_mul_assoc, cf_sub, cf_smul,
      hmul_stepFalse (E []) (letter none * Chat C) i w]
    have hchat_w : cf (Chat C) w = cf (expand C) w - cf (expand C * (letter none * Chat C)) w := by
      conv_lhs => rw [Chat_eq_sub C]
      rfl
    rw [hchat_w]
    unfold stepFalse
    split_ifs with h1
    · simp only [cf_sub]; ring
    · ring
  have hV_nil_iter :
      ∀ (m : ℕ) (w : List (Option (Fin q))) (i : Fin k),
        cf (V [] i) (List.replicate m none ++ w) =
          (stepFalse^[m] (fun j => cf (V [] j) w)) i := by
    intro m
    induction m with
    | zero => intro w i; rfl
    | succ m ih =>
      intro w i
      rw [List.replicate_succ, List.cons_append, hV_nil_none, Function.iterate_succ_apply']
      unfold stepFalse
      split_ifs with h1
      · exact ih w ⟨i.val + 1, h1⟩
      · rfl
  have hV_base (x : List (Fin q)) (i : Fin k) :
      cf (V x i) (List.replicate k none ++ v₂) = 0 := by
    have hEx_prop : ∀ u : List (Option (Fin q)),
        u = List.replicate k none ++ v₂ ∨
          (∃ m ≤ (List.replicate k none ++ v₂).length,
            u = (List.replicate k none ++ v₂).take m) →
        cf (E x i) u = mallowsColoring q p.t x * cf (E [] i) u := by
      intro u hu
      have hPu : cf (expand (mPref q p.t x)) u =
          mallowsColoring q p.t x * cf (expand (make (mallowsColoring q p.t))) u := by
        rcases hu with rfl | ⟨m, _, rfl⟩
        · rw [expand_mPref_k_gap_left hk hq p.pos p.lt htune x v₂,
            cf_expand_mallows_replicate_left hq p.pos p.lt k v₂]
        · by_cases hmk : m < k
          · have htake : (List.replicate k (none : Option (Fin q)) ++ v₂).take m =
                List.replicate m none := by
              rw [List.take_append_of_le_length (by simp; omega),
                List.take_replicate, Nat.min_eq_left hmk.le]
            rw [htake, expand_mPref_replicate_only hq p.pos p.lt x m]
            have hm1 : cf (expand (make (mallowsColoring q p.t))) (List.replicate m none) = 1 := by
              simpa [expand] using cf_expand_mallows_replicate_left hq p.pos p.lt m []
            rw [hm1, mul_one]
          · have hge_k : (List.replicate k (none : Option (Fin q))).length ≤ m := by
              simp; omega
            have htake : (List.replicate k (none : Option (Fin q)) ++ v₂).take m =
                List.replicate k none ++ v₂.take (m - k) := by
              rw [List.take_append, List.take_of_length_le hge_k, List.length_replicate]
            rw [htake, expand_mPref_k_gap_left hk hq p.pos p.lt htune x (v₂.take (m - k)),
              cf_expand_mallows_replicate_left hq p.pos p.lt k (v₂.take (m - k))]
      simp only [E, degrees, cf_make, mPref_nil, hPu]
      ring
    have hV_scale :
        cf (V x i) (List.replicate k none ++ v₂) =
          mallowsColoring q p.t x * cf (V [] i) (List.replicate k none ++ v₂) := by
      dsimp only [V]
      rw [cf_sub, cf_sub, hEx_prop _ (Or.inl rfl), cf_mul, cf_mul,
        mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmle : m ≤ (List.replicate k none ++ v₂).length := by
        have := Finset.mem_range.mp hm; omega
      rw [hEx_prop _ (Or.inr ⟨m, hmle, rfl⟩), mul_assoc]
    rw [hV_scale, hV_nil_iter k v₂ i, stepFalse_iter_self, mul_zero]
  have hV_some (x : List (Fin q)) (i : Fin k) (c : Fin q) (w : List (Option (Fin q))) :
      cf (V x i) (some c :: w) =
        stepFalse (fun j => cf (V (x ++ [c]) j) w) i -
          polyProd k p.t k (i.val + 1) * cf (V (x ++ [c]) ⟨0, hk⟩) w := by
    dsimp only [V]
    rw [cf_sub, cf_mul_cons, cf_letter_mul]
    simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
    have hEw := congrArg (fun s => cf s w) (htail_some x i c)
    have hsplit : tail (some c) (E x i) =
        make (fun u => stepFalse (fun j => cf (E (x ++ [c]) j) u) i) -
          polyProd k p.t k (i.val + 1) • E (x ++ [c]) ⟨0, hk⟩ := by
      ext u
      have hu := congrArg (fun s => cf s u) (htail_some x i c)
      simpa only [cf_sub, cf_smul, cf_make] using hu
    change cf (tail (some c) (E x i)) w -
      cf (tail (some c) (E x i) * (letter none * Chat C)) w = _
    rw [hEw, hsplit, sub_mul, smul_mul_assoc, cf_sub, cf_smul,
      hmul_stepFalse (E (x ++ [c])) (letter none * Chat C) i w]
    unfold stepFalse
    split_ifs <;> simp only [cf_make, cf_sub] <;> ring
  have hV_none (x : List (Fin q)) (i : Fin k) (w : List (Option (Fin q))) :
      cf (V x i) (none :: w) =
        polyProd k p.t k (i.val + 1) * mallowsColoring q p.t x * cf (V [] ⟨0, hk⟩) w +
          ∑ c : Fin q,
            (stepFalse (fun j => cf (V (x ++ [c]) j) w) i -
              polyProd k p.t k (i.val + 1) * cf (V (x ++ [c]) ⟨0, hk⟩) w) := by
    conv_lhs => dsimp only [V]
    rw [cf_sub, cf_mul_cons, hE_nil x i, cf_letter_mul]
    simp only [↓reduceIte]
    rw [hV_zero]
    have hEw := congrArg (fun s => cf s w) (htail_none x i)
    have hsplit : tail none (E x i) =
        ∑ c : Fin q,
          (make (fun u => stepFalse (fun j => cf (E (x ++ [c]) j) u) i) -
            polyProd k p.t k (i.val + 1) • E (x ++ [c]) ⟨0, hk⟩) := by
      ext u
      have hu := congrArg (fun s => cf s u) (htail_none x i)
      simpa only [cf_sum, cf_sub, cf_smul, cf_make] using hu
    change cf (tail none (E x i)) w -
      (- polyProd k p.t k (i.val + 1) * mallowsColoring q p.t x * cf (Chat C) w +
        cf (tail none (E x i) * (letter none * Chat C)) w) = _
    rw [hEw, hsplit, Finset.sum_mul, cf_sum, cf_sum]
    simp only [cf_make]
    have hsum_diff :
        (∑ c : Fin q,
          (stepFalse (fun j => cf (E (x ++ [c]) j) w) i -
            polyProd k p.t k (i.val + 1) * cf (E (x ++ [c]) ⟨0, hk⟩) w)) -
        (∑ c : Fin q,
          cf ((make (fun u => stepFalse (fun j => cf (E (x ++ [c]) j) u) i) -
            polyProd k p.t k (i.val + 1) • E (x ++ [c]) ⟨0, hk⟩) *
            (letter none * Chat C)) w) =
        ∑ c : Fin q,
          (stepFalse (fun j => cf (E (x ++ [c]) j - E (x ++ [c]) j * (letter none * Chat C)) w) i -
            polyProd k p.t k (i.val + 1) *
              cf (E (x ++ [c]) ⟨0, hk⟩ - E (x ++ [c]) ⟨0, hk⟩ * (letter none * Chat C)) w) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sub_mul, smul_mul_assoc, cf_sub, cf_smul,
        hmul_stepFalse (E (x ++ [c])) (letter none * Chat C) i w]
      unfold stepFalse
      split_ifs with h1
      · simp only [cf_sub]; ring
      · simp only [cf_sub]; ring
    dsimp only [V]
    linarith [hsum_diff]
  suffices hall : ∀ (u : List (Option (Fin q))) (x : List (Fin q)) (i : Fin k),
      cf (V x i) (u ++ List.replicate k none ++ v₂) = 0 by
    rw [← hV_zero]
    exact hall v₁ [] ⟨0, hk⟩
  intro u
  induction u with
  | nil =>
    intro x i
    rw [List.nil_append]
    exact hV_base x i
  | cons o u ih =>
    intro x i
    rcases o with _ | c
    · simp only [List.cons_append]
      rw [hV_none x i (u ++ List.replicate k none ++ v₂), ih [] ⟨0, hk⟩, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [ih (x ++ [c]) ⟨0, hk⟩, mul_zero, sub_zero]
      unfold stepFalse
      split_ifs with h1
      · exact ih (x ++ [c]) ⟨i.val + 1, h1⟩
      · rfl
    · simp only [List.cons_append]
      rw [hV_some x i c (u ++ List.replicate k none ++ v₂), ih (x ++ [c]) ⟨0, hk⟩,
        mul_zero, sub_zero]
      unfold stepFalse
      split_ifs with h1
      · exact ih (x ++ [c]) ⟨i.val + 1, h1⟩
      · rfl

end MallowsFactorization

end TruthMines.Results.CycleColoring
