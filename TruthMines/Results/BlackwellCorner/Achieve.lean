module

public import TruthMines.Results.BlackwellCorner.Opening
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The rate family

The opening costs one use. With silence probability p the extra
query occurs p/4 times per opening in the limit. The rates below
are totals in nats before division by 1+p/4.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical

open Pairs

def sent (p m : ℝ) := binEntropy p / 2 + p/4 * ahead m

def received (p m : ℝ) := (1-p)*log 2 + p/4 * back m

theorem scale_entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ent a b / (2*(a+b)) = binEntropy (a/(a+b)) / 2 := by
  have hc := add_pos ha hb
  have hh : 1 - a/(a+b) = b/(a+b) := by field_simp; ring
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,hh,log_div ha.ne' hc.ne',log_div hb.ne' hc.ne',ent]
  field_simp
  ring

theorem realize {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {t r s : ℝ} (ht : 0 < t) (hr : 0 < r) (hs : 0 < s)
    (h : ∀ P : Point, Gain P (Prod.fst : X × Y → X) Prod.snd t r s) : Rates r s t := by
  let P : Point := ⟨r/t, s/t, div_pos hr ht, div_pos hs ht⟩
  have hh : Gain P (Prod.fst : X × Y → X) Prod.snd t (t*P.a) (t*P.b) := by
    simpa only [P,mul_div_cancel₀ _ ht.ne'] using h P
  have hc := (bootstrap ht hh).scale ht
  simpa only [P,mul_div_cancel₀ _ ht.ne',mul_one] using hc

private theorem alphabets (A U M : Type) [Fintype A] [Fintype U] [Fintype M] [DecidableEq M]
    [Nonempty A] [Nonempty U] [Nonempty M]
    (h : (mass M + 2) * (2 * mass A / (2 * mass A + mass U)) < 1) :
    let p := mass A / (mass A + mass U)
    Rates (sent p (mass M)) (received p (mass M)) (1+p/4) := by
  let p := mass A / (mass A + mass U)
  have ha := mass_pos A
  have hu := mass_pos U
  have hp : 0 < p := by unfold p; positivity
  have hq : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr : 0 < sent p (mass M) := add_pos (half_pos (binEntropy_pos hp hq))
    (mul_pos (by positivity) (ahead_pos (mass_pos M)))
  have hs : 0 < received p (mass M) := add_pos (mul_pos (by linarith) ln2_pos)
    (mul_pos (by positivity) (back_pos (mass_pos M)))
  apply realize (X := A ⊕ U) (Y := Bool) (by change 0 < 1+p/4; positivity) hr hs
  intro P
  obtain ⟨e,he,hf⟩ := zeroEquiv (A := A) (U := U)
  have : Nonempty {w : Root A U // opening w = false} := Nonempty.map e inferInstance
  have j := (earned P h).relabel he.symm hf.symm
  have g := ask_keep (show Joint (Prod.fst : Root A U → _) Prod.snd from fun _ _ he ↦ he) opening Sum.isRight id (fun _ ↦ rfl)
    false j
  rw [zero_fraction] at g
  have hstep (z : ℝ) :
      (2 * mass A + mass U) / (2 * (mass A + mass U)) *
        (2 * mass A / (2 * mass A + mass U) / 2 * (z / 2)) = p/4*z := by
    unfold p
    field_simp
    ring
  rw [hstep 1,hstep,hstep,mul_one] at g
  apply g.mono le_rfl
  · have hh := opening_forward (A := A) (U := U)
    rw [scale_entropy ha hu] at hh
    exact add_le_add_left hh _
  · have hh := opening_reverse (A := A) (U := U)
    rw [show mass U * log 2 / (mass A+mass U) = (1-p)*log 2 by
      unfold p; field_simp; ring] at hh
    exact add_le_add_left hh _

private theorem rational_rates {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (h : ((m : ℝ)+2) * 2 * (a / ((a:ℝ)+b)) < 1) :
    let p := (a:ℝ)/(a+b)
    Rates (sent p m) (received p m) (1+p/4) := by
  have : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hx : (0:ℝ) < a := by exact_mod_cast ha
  have hy : (0:ℝ) < b := by exact_mod_cast hb
  have ht : (mass (Fin m) + 2) * (2 * mass (Fin a) / (2 * mass (Fin a) + mass (Fin b))) < 1 := by
    simp only [mass,Fintype.card_fin]
    rw [← mul_div_assoc,div_lt_one (by positivity)]
    rw [← mul_div_assoc,div_lt_one (by positivity)] at h
    linarith
  simpa only [mass,Fintype.card_fin] using alphabets (Fin a) (Fin b) (Fin m) ht

theorem inside {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x < a/((a:ℝ)+b) ∧ a/((a:ℝ)+b) < y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(y-x))
  have hd : 0 < y-x := sub_pos.mpr hxy
  have hp := (div_pos one_pos hd).trans hn
  have hh := (div_lt_iff₀ hd).mp hn
  let a := ⌊x * n⌋₊ + 1
  have ha : x*n < (a:ℝ) := by simpa [a] using Nat.lt_floor_add_one (x*n)
  have he : (a:ℝ) < y*n := by
    unfold a
    push_cast
    linarith [Nat.floor_le (mul_nonneg hx hp.le)]
  have he' : (a:ℝ) < n := he.trans_le (by simpa using mul_le_mul_of_nonneg_right hy hp.le)
  have hlt : a < n := by exact_mod_cast he'
  refine ⟨a,n-a,by unfold a; omega,by omega,?_⟩
  rw [← Nat.cast_add,Nat.add_sub_of_le hlt.le,lt_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨ha,he⟩

open scoped Topology

theorem strategy {p : ℝ} (hp : 0 < p) (hp' : p < 1) {m : ℕ} (hm : 0 < m)
    (h : ((m:ℝ)+2) * 2 * p < 1) :
    Rates (sent p m) (received p m) (1+p/4) := by
  intro u hu l hl r hr
  have hf : Continuous (fun t : ℝ ↦ sent t m) := by unfold sent; fun_prop
  have hg : Continuous (fun t : ℝ ↦ received t m) := by unfold received; fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 p, l < sent t m ∧ r < received t m :=
    (hf.continuousAt.eventually (lt_mem_nhds hl)).and
      (hg.continuousAt.eventually (lt_mem_nhds hr))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨a,b,ha,hb,hx,ht⟩ := inside (le_max_left 0 (p-δ)) (max_lt hp (by linarith)) hp'.le
  let t := (a:ℝ)/(a+b)
  have hh : dist t p < δ := by
    rw [Real.dist_eq,abs_lt]
    change t < _ at ht
    change max _ _ < t at hx
    constructor <;> linarith [le_max_right 0 (p-δ)]
  have hi : ((m:ℝ)+2)*2*t < 1 :=
    (mul_lt_mul_of_pos_left ht (by positivity)).trans h
  exact rational_rates ha hb hm hi u (by change 1 + t/4 < u; linarith) l (hd hh).1 r (hd hh).2

end TruthMines.BMC.Corner
