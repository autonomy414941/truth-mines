module

public import TruthMines.BinaryMultiplyingChannel.Branches

/-!
# Unequal message rates on the binary multiplying channel

Rates are in nats. The alphabets for the two terminals can differ. The
time parameter lets us express the least cost of sending one unit of
a fixed pair of rates.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

abbrev Stream := ℕ → Labels

def size (L : Labels) := log (mass L.type)

def Load (L : Stream) (a : ℝ) : Prop :=
  ∀ r : ℝ, r < a → ∀ᶠ n : ℕ in atTop, n * r ≤ size (L n)

def pair (L R : Labels) : Labels :=
  ⟨L.type × R.type, inferInstance, inferInstance⟩

def nil : Labels := ⟨Unit, inferInstance, inferInstance⟩

def words (X : Type) [Fintype X] [Nonempty X] : Stream :=
  fun n ↦ ⟨Word X n, inferInstance, inferInstance⟩

theorem size_pair (L R : Labels) : size (pair L R) = size L + size R := by
  change log (mass (L.type × R.type)) = _
  rw [mass_prod, log_mul (mass_pos _).ne' (mass_pos _).ne']
  rfl

theorem size_nonneg (L : Labels) : 0 ≤ size L :=
  log_nonneg (by unfold mass; exact_mod_cast Fintype.card_pos (α := L.type))

theorem Load.zero (L : Stream) : Load L 0 :=
  fun _ hr ↦ Eventually.of_forall fun n ↦
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hr.le).trans (size_nonneg _)

theorem Load.mono {L : Stream} {r s : ℝ} (h : Load L r) (hs : s ≤ r) : Load L s :=
  fun t ht ↦ h t (ht.trans_le hs)

theorem Load.pair {L R : Stream} {r s : ℝ} (h : Load L r) (j : Load R s) :
    Load (fun n ↦ Corner.pair (L n) (R n)) (r + s) := by
  intro t ht
  obtain ⟨u, hu, hu'⟩ := exists_between (show t - s < r by linarith)
  filter_upwards [h u hu', j (t - u) (by linarith)] with n hn hm
  rw [size_pair]
  linarith

theorem load_words (X : Type) [Fintype X] [Nonempty X] :
    Load (words X) (log (mass X)) := by
  intro t ht
  filter_upwards with n
  change _ ≤ log (mass (Fin n → X))
  simp only [mass, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow]
  exact mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg n)

theorem Load.scale {L : Stream} {r c : ℝ} (h : Load L r) (hc : 0 < c) :
    Load (fun n ↦ L ⌈n * c⌉₊) (c * r) := by
  intro t ht
  by_cases hp : t ≤ 0
  · exact Eventually.of_forall fun n ↦
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hp).trans (size_nonneg _)
  have he : t / c < r := (div_lt_iff₀ hc).mpr (by linarith)
  filter_upwards [(scale_tendsto hc).eventually (h _ he)] with n hn
  refine le_trans ?_ hn
  calc
    (n : ℝ) * t = n * c * (t / c) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (div_nonneg (by linarith) hc.le)

/-- A fixed scale works also when we need to round the block length up. -/
theorem scale_time {c t s : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hs : c * t < s) :
    ∃ u : ℝ, t < u ∧ ∀ᶠ n : ℕ in atTop, (⌈n * c⌉₊ : ℝ) * u ≤ n * s := by
  obtain ⟨a, b, ha, hb, hm⟩ := round_budget hc.le ht hs
  refine ⟨b, hb, ?_⟩
  filter_upwards [hm] with n hn
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg n)))) (ht.trans hb.le)) hn

/-- Two independent, uniform messages, both recovered with vanishing
joint error. For each block size the number of uses is fixed in advance. -/
def Rates (a b t : ℝ) : Prop :=
  ∀ u : ℝ, t < u → ∀ l : ℝ, l < a → ∀ r : ℝ, r < b → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ (L R : Labels) (k : ℕ)
      (f : L.type → R.type → R.type) (g : L.type → R.type → L.type),
      (n : ℝ) * l ≤ size L ∧ (n : ℝ) * r ≤ size R ∧ (k : ℝ) ≤ n * u ∧
        Talk k f g ∧ error f g ≤ ε

variable {a b t : ℝ}

theorem Rates.mono {a' b' t' : ℝ} (h : Rates a b t) (ha : a' ≤ a) (hb : b' ≤ b)
    (ht : t ≤ t') : Rates a' b' t' :=
  fun u hu l hl r hr ↦ h u (ht.trans_lt hu) l (hl.trans_le ha) r (hr.trans_le hb)

theorem Rates.nonneg (h : Rates a b t) : 0 ≤ t := by
  by_contra! hneg
  obtain ⟨n, hn, _, _, k, _, _, _, _, hk, _⟩ :=
    ((eventually_gt_atTop 0).and
      (h (t/2) (by linarith) (a-1) (by linarith) (b-1) (by linarith) 1 one_pos)).exists
  exact (not_lt.mpr (Nat.cast_nonneg k)) (hk.trans_lt
    (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) (by linarith)))

theorem Rates.scale {c : ℝ} (h : Rates a b t) (hc : 0 < c) :
    Rates (c * a) (c * b) (c * t) := by
  intro u hu l hl r hr ε hε
  obtain ⟨v, hv, hscale⟩ := scale_time hc h.nonneg hu
  have ha : l / c < a := (div_lt_iff₀ hc).mpr (by linarith)
  have hb : r / c < b := (div_lt_iff₀ hc).mpr (by linarith)
  filter_upwards [hscale, (scale_tendsto hc).eventually (h v hv _ ha _ hb ε hε)]
    with n hn hm
  obtain ⟨L,R,k,f,g,hL,hR,hk,ht,he⟩ := hm
  have step (X : Labels) (x : ℝ) (hx : (⌈n * c⌉₊ : ℝ) * (x / c) ≤ size X) :
      n * x ≤ size X := by
    by_cases h₀ : x ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h₀).trans (size_nonneg X)
    calc
      (n : ℝ) * x = n * c * (x / c) := by field_simp
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
        (div_nonneg (by linarith) hc.le)) hx
  exact ⟨L, R, k, f, g, step L l hL, step R r hR, hk.trans hn, ht, he⟩

theorem base_rates : Rates (log 2) (log 2) 2 := by
  intro t ht l hl r hr ε hε
  filter_upwards [load_words Bool l (by simpa [mass] using hl),
    load_words Bool r (by simpa [mass] using hr)] with n hn hm
  have j := (talk_word n (id : Word Bool n → Word Bool n)
    (fun _ : Word Bool n ↦ fun _ ↦ true)).parallel
    (talk_word n (fun _ ↦ fun _ ↦ true) id)
  refine ⟨words Bool n, words Bool n, n + n, fun _ y ↦ y, fun x _ ↦ x, hn, hm,
    ?_, ?_, ?_⟩
  · push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · simpa [words] using j.post (fun _ v ↦ v.2) (fun _ v ↦ v.1)
  · simpa [error, ind] using hε.le

def tariff (a b : ℝ) : ℝ := sInf {t | Rates a b t}

theorem tariff_le (h : Rates a b t) : tariff a b ≤ t :=
  csInf_le ⟨0, fun _ hg ↦ Rates.nonneg hg⟩ h

theorem tariff_rates (a b : ℝ) : Rates a b (tariff a b) := by
  let c := (|a| + |b| + 1) / log 2
  have hc : 0 < c := div_pos (by positivity) ln2_pos
  have h : Rates a b (c*2) := by
    apply (base_rates.scale hc).mono _ _ le_rfl <;>
      rw [show c * log 2 = |a| + |b| + 1 by unfold c; field_simp [ln2_pos]] <;>
      linarith [le_abs_self a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  intro u hu
  obtain ⟨v, hv, hv'⟩ := exists_lt_of_csInf_lt (show {t | Rates a b t}.Nonempty from
    ⟨_, h⟩) hu
  exact (show Rates a b v from hv) u hv'

end TruthMines.BMC.Corner
