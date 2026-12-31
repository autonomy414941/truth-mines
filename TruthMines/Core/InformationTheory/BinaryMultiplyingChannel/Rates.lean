module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions
public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Exact
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Cardinality arithmetic, nonadaptive exact decoding, nonemptiness of
the operational rate sets, and the scaling and infimal running-time
calculus for the unequal-rate region. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

open Finset Filter Real Topology
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

theorem mass_pos (Ω : Type) [Fintype Ω] [Nonempty Ω] : 0 < mass Ω :=
  Nat.cast_pos.mpr Fintype.card_pos

@[simp] theorem mass_prod (X Y : Type) [Fintype X] [Fintype Y] :
    mass (X × Y) = mass X * mass Y := by simp [mass]

@[simp] theorem mass_sum (X Y : Type) [Fintype X] [Fintype Y] :
    mass (X ⊕ Y) = mass X + mass Y := by simp [mass]

theorem mass_equiv {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (e : Ω ≃ Γ) : mass Ω = mass Γ :=
  congrArg _ (Fintype.card_congr e)

theorem ln2_pos : 0 < log 2 := log_pos (by norm_num)

/-- A uniform finite-block sum-rate ceiling bounds the common symmetric rate. -/
theorem SymmetricRate.le_of_sum_bound {P : ℝ → ℕ → ℕ → ℕ → Prop} {r c : ℝ}
    (h : SymmetricRate P r)
    (hbound : ∀ ε n a b, 0 < ε → 0 < a → 0 < b → P ε n a b →
      log a + log b ≤ 2 * c * n * log 2) : r ≤ c := by
  by_contra! hr
  let ε := (r-c)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨n,a,b,hn,ha,hb,h₁,h₂,hP⟩ := h ε hε 1
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hlt : c < r-ε := by unfold ε; linarith
  have hl := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hp) ln2_pos
  nlinarith only [h₁,h₂,hl,hbound ε n a b hε ha hb hP]

theorem scale_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ ⌈n * s⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hs)

theorem round_budget {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b < r) :
    ∃ s t : ℝ, a < s ∧ b < t ∧
      ∀ᶠ n : ℕ in atTop, (⌈n * s⌉₊ : ℝ) * t ≤ n * r := by
  have hc : Continuous (fun z : ℝ ↦ (a + z) * (b + z)) := by fun_prop
  have hh := (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
    (gt_mem_nhds (show (a + 0) * (b + 0) < r by simpa using h))
  obtain ⟨z, hz, hz'⟩ := (eventually_mem_nhdsWithin.and hh).exists
  have hp : 0 < z := hz
  let s := a + z
  let t := b + z
  have hs : 0 < s := by unfold s; linarith
  have ht : 0 < t := by unfold t; linarith
  have hst : s * t < r := hz'
  refine ⟨s, t, by unfold s; linarith, by unfold t; linarith, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
    (sub_pos.mpr hst)).eventually (eventually_ge_atTop t)] with n hn
  have h' := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hs.le)) ht
  change t ≤ n * (r - s * t) at hn
  nlinarith

namespace Feedback

variable {A B : Type} {n : ℕ}

theorem NoFeedback.protocol [Nonempty A] [Nonempty B]
    {u : A → Word Bool n} {v : B → Word Bool n} (h : NoFeedback u v) :
    Talk n (fun (_ : A) (b : B) ↦ b) (fun (a : A) (_ : B) ↦ a) := by
  let f := fun a ↦ Function.invFun (fun b ↦ output (u a) (v b))
  let g := fun b ↦ Function.invFun (fun a ↦ output (u a) (v b))
  have hf : ∀ a b, f a (output (u a) (v b)) = b :=
    fun a ↦ Function.leftInverse_invFun (h.1 a)
  have hg : ∀ a b, g b (output (u a) (v b)) = a :=
    fun a b ↦ Function.leftInverse_invFun (h.2 b) a
  simpa only [hf,hg] using (show Talk n (fun a b ↦ f a (output (u a) (v b)))
    (fun a b ↦ g b (output (u a) (v b))) from (talk_word n u v).post f g)

theorem cancel {x y z : Word Bool n} (e : silent y \ silent x = silent z \ silent x) :
    output x y = output x z := by
  funext i
  have hh := Finset.ext_iff.mp e i
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;>
    simp [silent,output,hx,hy,hz] at hh ⊢

theorem NoFeedback.silent_left {u : A → Word Bool n} {v : B → Word Bool n}
    (h : NoFeedback u v) (b : B) : Function.Injective (fun a ↦ silent (u a) \ silent (v b)) := by
  intro a a' e
  apply h.2 b
  have hh := cancel (x := v b) e
  funext j
  simpa [output, Bool.and_comm] using congrFun hh j

theorem NoFeedback.silent_right {u : A → Word Bool n} {v : B → Word Bool n}
    (h : NoFeedback u v) (a : A) : Function.Injective (fun b ↦ silent (v b) \ silent (u a)) :=
  fun _ _ e ↦ h.1 a (cancel e)

theorem NoFeedbackAchievable.zero : NoFeedbackAchievable 0 := by
  intro ε hε n
  let u := fun (_ : Fin 1) (_ : Fin n) ↦ false
  have hz : (0 - ε) * n * log 2 ≤ log (↑(1 : ℕ)) := by
    simp only [Nat.cast_one,log_one,zero_sub,neg_mul,neg_nonpos]
    exact mul_nonneg (by positivity) (log_pos (by norm_num)).le
  exact ⟨n,1,1,le_rfl,Nat.one_pos,Nat.one_pos,hz,hz,u,u,fun _ _ _ _ ↦ Subsingleton.elim ..,
    fun _ _ _ _ ↦ Subsingleton.elim ..⟩

end Feedback

/-- The trivial perfect code uses the zero-rate nonadaptive witness. -/
theorem ZeroErrorAchievable.zero : ZeroErrorAchievable 0 := by
  intro ε hε n
  obtain ⟨k,a,b,hk,ha,hb,h₁,h₂,u,v,h⟩ := Feedback.NoFeedbackAchievable.zero ε hε n
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  exact ⟨k,a,b,hk,ha,hb,h₁,h₂,_,_,h.protocol,fun _ _ ↦ ⟨rfl,rfl⟩⟩

/-- The same zero-rate perfect code has zero uniform joint error. -/
theorem SymmetricAchievable.zero : SymmetricAchievable 0 := by
  intro ε hε n
  obtain ⟨k,a,b,hk,ha,hb,h₁,h₂,f,g,ht,he⟩ := ZeroErrorAchievable.zero ε hε n
  have h (i : Fin a) (j : Fin b) : ind (f i j ≠ j ∨ g i j ≠ i) = 0 := by
    simp [(he i j).1, (he i j).2, ind]
  exact ⟨k,a,b,hk,ha,hb,h₁,h₂,f,g,ht,by simpa [error,h] using hε.le⟩

namespace Corner

abbrev Stream := ℕ → Labels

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
  refine ⟨words Bool n, words Bool n, n + n, fun _ y ↦ y, fun x _ ↦ x, hn, hm,
    ?_, ?_, ?_⟩
  · push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · simpa [words, Exact, two_mul] using Exact.bits n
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

end Corner

end TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
