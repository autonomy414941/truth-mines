module

public import TruthMines.Results.FiveBody.PassageAccounting
public import TruthMines.Results.FiveBody.PhysicalShells

/-!
# Power Scaling, Exterior Limits, and Slab Payments

Power/direct/edge scaling, slab scales/losses/budgets/powers/radii, exterior axis and limits, free center, chart cost, slab cost, and slab payments.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Power scales for the occupation tests

The speed is k²⁰⁰⁰, the exterior cutoff k⁸⁰⁰ and the high messenger
threshold k¹⁵⁰⁰. All coefficients independent of k may be collected
into a fixed F. One power of k absorbs the fixed losses.
-/

section

namespace PhaseChange
open Real

structure Large (F k : ℝ) : Prop where
  fixed : 2 ≤ F
  absorb : 2^30 * F^100 ≤ k

namespace Large

variable {F k : ℝ} (h : Large F k)
include h

lemma one : 1 ≤ F := by linarith [h.fixed]
lemma pos : 0 < F := by linarith [h.fixed]

lemma small {a b : ℕ} (ha : a ≤ 30) (hb : b ≤ 100) : 2^a * F^b ≤ k := by
  refine le_trans ?_ h.absorb
  have := h.one
  gcongr
  norm_num

lemma le : F ≤ k := by simpa using h.small (by decide : 0 ≤ 30) (by decide : 1 ≤ 100)
lemma two : 2 ≤ k := h.fixed.trans h.le
lemma base : 1 ≤ k := h.one.trans h.le
lemma kpos : 0 < k := h.pos.trans_le h.le

lemma power {a b : ℕ} (he : a ≤ b) : k^a ≤ k^b := pow_le_pow_right₀ h.base he

lemma at_least {n : ℕ} (hn : 1 ≤ n) : F ≤ k^n :=
  h.le.trans (by simpa using h.power hn)

lemma between {x : ℝ} {a b : ℕ} (ha : a ≤ 10000) (hb : b ≤ 10000)
    (hl : 1/k^a ≤ x) (hu : x ≤ k^b) : InRange k x :=
  ⟨le_trans (one_div_le_one_div_of_le (pow_pos h.kpos a) (h.power ha)) hl,hu.trans (h.power hb)⟩

lemma simple {x : ℝ} {b : ℕ} (hb : b ≤ 10000) (hl : 1 ≤ x) (hu : x ≤ k^b) :
    InRange k x := h.between (by decide : 0 ≤ 10000) hb (by simpa) hu

lemma const_range : InRange k 1 :=
  h.simple (by decide : 0 ≤ 10000) le_rfl (by simp)

lemma ratio {x : ℝ} {b : ℕ} (hb : b ≤ 10000) (hl : 1 ≤ x) (hu : x ≤ k^b) :
    InRange k (F/x) := by
  refine h.between hb (by decide : 1 ≤ 10000) ?_ ?_
  · have := h.one
    have hx : 0 < x := by linarith
    gcongr
  · rw [pow_one]
    exact (div_le_self h.pos.le hl).trans h.le

lemma times {x : ℝ} {b : ℕ} (hb : b+1 ≤ 10000) (hl : 1 ≤ x) (hu : x ≤ k^b) :
    InRange k (F*x) := by
  refine h.simple hb (one_le_mul_of_one_le_of_one_le h.one hl) ?_
  rw [pow_succ']
  exact mul_le_mul h.le hu (by linarith) h.kpos.le

lemma short {x : ℝ} {a b : ℕ} (ha : a ≤ 10000) (hb : b+1 ≤ 10000)
    (hl : 1/k^a ≤ x) (hu : x ≤ k^b) : InRange k (F*x) := by
  have hk := h.kpos
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  refine h.between ha hb (hl.trans (le_mul_of_one_le_left hx.le h.one)) ?_
  rw [pow_succ']
  exact mul_le_mul h.le hu hx.le hk.le

lemma suppress {a b c d : ℕ} (ha : a ≤ 30) (hb : b ≤ 100) (hc : 1+c ≤ d) :
    2^a * F^b * k^c ≤ k^d := by
  refine le_trans (mul_le_mul_of_nonneg_right (h.small ha hb) (pow_nonneg h.kpos.le _)) ?_
  simpa only [pow_add,pow_one] using h.power hc

lemma scaled {b : ℕ} : F*k^b ≤ k^(b+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right h.le (pow_nonneg h.kpos.le _)

end Large

end PhaseChange

end

/-!
## Scalar bounds for the directly negligible tests

D is an upper radius for the distance to the third particle, W for
its relative momentum and P for one exterior separation.
-/

section

namespace PhaseChange
open Real

def directShell (F v D W P : ℝ) : Shell :=
  ⟨F*v,P,F*v,F/v^2,F/v,D,W,1,1,1⟩

def directRate (F v D : ℝ) := F / (v^5 * D^4)

structure Direct (F k D W P : ℝ) : Prop where
  lower : 1 / (k^2000)^2 ≤ D
  upper : D ≤ k^3000
  speed : 1 ≤ W
  momentum : W ≤ F*k^2000
  distance : 1 ≤ P
  length : P ≤ F*k^2000
  cases : P ≤ F*k^800 ∨ 1/k^1996 ≤ D ∨ (1/k^3000 ≤ D ∧ W ≤ F*k^1500)

variable {F k D W P v : ℝ}

lemma direct_range (h : Large F k)
    (hd : InRange k D) (hw : InRange k W) (hp : InRange k P) :
    (directShell F (k^2000) D W P).Bounded k := by
  have hv := one_le_pow₀ (n := 2000) h.base
  have hm := h.times (by decide : 2000+1 ≤ 10000) hv le_rfl
  exact ⟨hm,hp,hm,h.ratio (by decide : 4000 ≤ 10000) (one_le_pow₀ hv)
    (by rw [← pow_mul]),h.ratio (by decide : 2000 ≤ 10000) hv le_rfl,
    hd,hw,h.const_range,h.const_range,h.const_range⟩

lemma Direct.range (hd : Direct F k D W P) (h : Large F k) :
    (directShell F (k^2000) D W P).Bounded k := by
  apply direct_range h
  · apply h.between (by decide : 4000 ≤ 10000) (by decide : 3000 ≤ 10000) _ hd.upper
    simpa only [← pow_mul] using hd.lower
  · exact h.simple (by decide) hd.speed (hd.momentum.trans h.scaled)
  · exact h.simple (by decide) hd.distance (hd.length.trans h.scaled)

lemma double_range (h : Large F k) (hl : 1 / (k^2000)^2 ≤ D) (hu : D ≤ k^3000) :
    (directShell F (k^2000) D 1 (F*D)).Bounded k := by
  rw [← pow_mul] at hl
  exact direct_range h (h.between (by decide) (by decide) hl hu) h.const_range
    (h.short (by decide) (by decide) hl hu)

lemma direct_raw (hf : 0 < F) (hv : 1 ≤ v) (hd : 0 < D) (hw : 0 ≤ W) (hk : 0 < k) :
    directRate F v D * (directShell F v D W P).Price F v .direct * (2^18*k) ≤
      2^21 * F^11 * k * W^3 * P^2 / (v^6 * D) := by
  have hv' : 0 < v := by linarith
  have he : F+F/v ≤ 2*F := by linarith [div_le_self hf.le hv]
  simp only [directRate,directShell,Shell.Price]
  calc
    _ ≤ F / (v^5 * D^4) * (D^3 * W^3 * (F*v)^3 * (2*F)^3 * P^2 *
        (F*v) * (F/v) * (F/v^2)^2) * (2^18*k) := by gcongr
    _ = _ := by field_simp

lemma double_raw (hf : 0 < F) (hv : 1 ≤ v) (hd : 0 < D) (hk : 0 < k) :
    directRate F v D * (directShell F v D 1 (F*D)).Price F v .double * (2^18*k) ≤
      2^21 * F^13 * k / (v^9 * D^2) := by
  have hv' : 0 < v := by linarith
  have he : F+F/v ≤ 2*F := by linarith [div_le_self hf.le hv]
  simp only [directRate,directShell,Shell.Price]
  calc
    _ ≤ F / (v^5 * D^4) * (1/v^3 * (F*v)^3 * (2*F)^3 * (F*D)^2 *
        (F*v) * (F/v) * (F/v^2)^2) * (2^18*k) := by gcongr
    _ = _ := by field_simp

end PhaseChange

end

/-!
## Power savings and pointwise payments for direct occupation
-/

section

namespace PhaseChange
open Real

variable {F k D W P : ℝ}

lemma direct_exponents (h : Large F k) (hw : 0 ≤ W) (hp : 0 ≤ P)
    {a b c : ℕ} (hD : 1/k^a ≤ D) (hW : W ≤ F*k^b) (hP : P ≤ F*k^c)
    (hex : 1+(1+3*b+2*c+a) ≤ 12000) :
    2^21 * F^11 * k * W^3 * P^2 ≤ (k^2000)^6 * D := by
  have hf := h.pos
  have hk := h.kpos
  calc
    _ ≤ 2^21 * F^11 * k * (F*k^b)^3 * (F*k^c)^2 := by gcongr
    _ = 2^21 * F^16 * k^(1+3*b+2*c+a) / k^a := by
      simp only [pow_add,pow_mul' k, pow_one]
      field_simp
    _ ≤ k^12000 / k^a := div_le_div_of_nonneg_right
      (h.suppress (by decide) (by decide) hex) (by positivity)
    _ = (k^2000)^6 * (1/k^a) := by rw [← pow_mul,mul_one_div]
    _ ≤ _ := by gcongr

lemma Direct.budget (hd : Direct F k D W P) (h : Large F k) :
    directRate F (k^2000) D * (directShell F (k^2000) D W P).Price F (k^2000) .direct *
      (2^18*k) ≤ 1 := by
  have hk := h.kpos
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd.lower
  have hw : 0 ≤ W := zero_le_one.trans hd.speed
  have hp : 0 ≤ P := zero_le_one.trans hd.distance
  apply (direct_raw h.pos (one_le_pow₀ h.base) hD hw hk).trans
  rw [div_le_one (by positivity)]
  rcases hd.cases with hh|hh|⟨hh,ht⟩
  · have hl := hd.lower
    rw [← pow_mul] at hl
    exact direct_exponents h hw hp hl hd.momentum hh (by decide)
  · exact direct_exponents h hw hp hh hd.momentum hd.length (by decide)
  · exact direct_exponents h hw hp hh ht hd.length (by decide)

lemma double_budget (h : Large F k) (hl : 1 / (k^2000)^2 ≤ D) :
    directRate F (k^2000) D * (directShell F (k^2000) D 1 (F*D)).Price F (k^2000) .double *
      (2^18*k) ≤ 1 := by
  have hk := h.kpos
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl
  apply (double_raw h.pos (one_le_pow₀ h.base) hD hk).trans
  rw [div_le_one (by positivity)]
  calc
    _ ≤ k^10000 := by
      simpa only [pow_one] using h.suppress
        (by decide : 21 ≤ 30) (by decide : 13 ≤ 100) (by decide : 1+1 ≤ 10000)
    _ = (k^2000)^9 * (1/(k^2000)^2)^2 := by field_simp
    _ ≤ _ := by gcongr

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

variable [DecidableEq ι] {n : ℕ} {a : FullPhase ι}

lemma double_paid (h : Large F (scale n)) (hl : 1/((scale n)^2000)^2 ≤ D) (hu : D ≤ (scale n)^3000)
    (ha : a ∈ cell hm p e (directShell F ((scale n)^2000) D 1 (F*D)) F ((scale n)^2000) .double) :
    ENNReal.ofReal (directRate F ((scale n)^2000) D *
      weight hm p e ((scale n)^2000) .double a) ≤ cost hm F ((scale n)^2000) n a := by
  have hk := h.kpos
  have hf := h.pos
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hw := weight_nonneg hm p e (pow_pos hk 2000) .double a
  apply cost_pays hm p e hf (by positivity) (double_range h hl hu) ha trivial
    (mul_nonneg (by unfold directRate; positivity) hw)
  convert mul_le_mul_of_nonneg_left (double_budget h hl) hw using 1 <;> ring

end PhaseChange

end

/-!
## Cost of the exterior boundary slab

The small spin cuts down both the momentum of the messenger and
one component of the binary spin. Both cuts matter at low speeds.
-/

section

namespace PhaseChange
open Real

def edgeShell (F k V D : ℝ) : Shell :=
  ⟨F*V,F*k^800,F*V,F/V^2,F/V,D,F*V,F/k^1500,F*k^800*(F*V),1⟩

variable {F k V D : ℝ}

lemma edge_range (h : Large F k) (hv : 1 ≤ V) (hu : V ≤ k^2001)
    (hl : 1 / (k^2000)^2 ≤ D) (hd : D ≤ F) :
    (edgeShell F k V D).Bounded k := by
  have hm := h.times (by decide) hv hu
  have hq := h.times (by decide : 800+1 ≤ 10000) (one_le_pow₀ h.base) le_rfl
  have hr := h.ratio (by decide : 4002 ≤ 10000) (one_le_pow₀ hv)
    (show V^2 ≤ k^4002 by
      exact le_trans (pow_le_pow_left₀ (by linarith) hu 2) (pow_mul _ _ _).symm.le)
  rw [← pow_mul] at hl
  have hn := h.between (by decide) (by decide : 1 ≤ 10000) hl (hd.trans (h.at_least le_rfl))
  have hk := h.kpos
  have ht := h.pos
  have hv' : 0 < V := by linarith
  refine ⟨hm,hq,hm,hr,h.ratio (by decide) hv hu,hn,hm,
    h.ratio (by decide : 1500 ≤ 10000) (one_le_pow₀ h.base) le_rfl,?_,h.const_range⟩
  apply h.simple (by decide : (800+1)+(2001+1) ≤ 10000)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ h.base))
      (one_le_mul_of_one_le_of_one_le h.one hv))
  rw [pow_add]
  exact mul_le_mul h.scaled ((mul_le_mul_of_nonneg_left hu ht.le).trans h.scaled)
    (by positivity) (by positivity)

lemma edge_raw {H : ℝ} (hf : 0 < F) (hk : 0 < k) (hv : 0 < V) (hH : H = k^1500)
    (hh : 1 ≤ H) (hl : 0 < D) (hd : D ≤ F) {A B : ℝ} (ha' : 0 < A) (hb' : 0 < B)
    (ha : F/H+F/V ≤ 2*F/A) (hb : min (F/V) (F/H) ≤ F/B) :
    F*V/k^800 * (edgeShell F k V D).Price F (k^2000) .incoming * (2^18*k) ≤
      2^23 * F^17 * k^801 * V^2 / (A^2*B) := by
  subst H
  have he : F+F/k^1500 ≤ 2*F := by linarith [div_le_self hf.le hh]
  simp only [edgeShell,Shell.Price]
  calc
    _ ≤ F*V/k^800 * ((F*V)^2 * (2*F)^3 * (F*k^800*(F*V)) * (F*k^800) * (F*V) * F *
        (F*V) * (2*F/A)^2 * (F/B) * (F/V^2)^2) * (2^18*k) := by gcongr
    _ = _ := by field_simp

lemma edge_budget (h : Large F k) (hv : 1 ≤ V) (hu : V ≤ k^2001)
    (hl : 1 / (k^2000)^2 ≤ D) (hd : D ≤ F) :
    F*V/k^800 * (edgeShell F k V D).Price F (k^2000) .incoming * (2^18*k) ≤ 1 := by
  have hk := h.kpos
  have hf := h.pos
  have hv' : 0 < V := by linarith
  have hh := one_le_pow₀ (n := 1500) h.base
  have hh' : 0 < k^1500 := by positivity
  have hd' : 0 < D := lt_of_lt_of_le (by positivity) hl
  rcases le_total V (k^1500) with hvh|hvh
  · have he := div_le_div_of_nonneg_left hf.le hv' hvh
    apply (edge_raw hf hk hv' rfl hh hd' hd hv' hh'
      (by rw [mul_div_assoc]; linarith) (min_le_right _ _)).trans
    rw [div_le_one (by positivity),mul_comm (V^2)]
    exact mul_le_mul_of_nonneg_right (h.suppress (by decide) (by decide) (by decide)) (sq_nonneg _)
  · have he := div_le_div_of_nonneg_left hf.le hh' hvh
    apply (edge_raw hf hk hv' rfl hh hd' hd hh' hv'
      (by rw [mul_div_assoc]; linarith) (min_le_left _ _)).trans
    rw [div_le_one (by positivity),← pow_mul]
    refine le_trans (b := 2^23 * F^17 * k^(801+2001) * V) ?_ ?_
    · rw [pow_add,← mul_assoc, sq V,← mul_assoc]
      gcongr
    · exact mul_le_mul_of_nonneg_right (h.suppress (by decide) (by decide) (by decide)) hv'.le

end PhaseChange

end

/-!
## Scalar parameters on the incoming unit slab

Here V is r²⁰, w is one plus the messenger momentum norm, and l is
the triple spin norm. The effective spin tolerance includes F/V.
-/

section

namespace PhaseChange
open Real

structure Slab (F k r D w l : ℝ) : Prop where
  large : Large F k
  lower : k^39 ≤ r
  upper : r ≤ k^101
  length : 1/(k^2000)^2 ≤ D
  size : D ≤ F
  speed : 1 ≤ w
  limit : w ≤ F*r^20
  spin : 0 ≤ l
  wide : l ≤ k^7
  narrow : k^1500/4 ≤ w ∨ l ≤ F/k^1500

def tolerance (F r l : ℝ) := max l (F/r^20)
def slabRate (F w l : ℝ) := F*w/(1+w*l)^3
def loss (F r w l : ℝ) := (tolerance F r l)^2/(1+w*l)^3

namespace Slab

variable {F k r D w l : ℝ} (h : Slab F k r D w l)
include h

lemma one : 1 ≤ r := (one_le_pow₀ h.large.base).trans h.lower
lemma pos : 0 < r := zero_lt_one.trans_le h.one
lemma vel : 1 ≤ r^20 := one_le_pow₀ h.one
lemma wpos : 0 < w := zero_lt_one.trans_le h.speed
lemma dpos : 0 < D := by
  have := h.large.kpos
  exact lt_of_lt_of_le (by positivity) h.length

lemma powered_low (a : ℕ) : k^(39*a) ≤ r^a := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg h.large.kpos.le _) h.lower _

lemma powered_high (a : ℕ) : r^a ≤ k^(101*a) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ h.pos.le h.upper _

lemma tpos : 0 < tolerance F r l :=
  (div_pos h.large.pos (pow_pos h.pos _)).trans_le (le_max_right _ _)

lemma twide : tolerance F r l ≤ k^7 := by
  refine max_le h.wide ((div_le_self h.large.pos.le h.vel).trans ?_)
  exact h.large.at_least (by decide)

lemma denom : 1 ≤ 1+w*l := le_add_of_nonneg_right (mul_nonneg h.wpos.le h.spin)

lemma loss_bound : loss F r w l ≤ (tolerance F r l)^2 :=
  div_le_self (sq_nonneg _) (one_le_pow₀ h.denom)

lemma normalized : w^2 * loss F r w l ≤ F^4 := by
  have hw := h.wpos
  have hr := h.pos
  have hf := h.large.pos
  have h₀ : 0 < 1+w*l := zero_lt_one.trans_le h.denom
  have hh : w*tolerance F r l ≤ F^2 * (1+w*l) := by
    rw [tolerance,mul_max_of_nonneg _ _ hw.le]
    refine max_le ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left h₀.le (one_le_pow₀ h.large.one))) ?_
    have hb := mul_le_mul_of_nonneg_right h.limit (show 0 ≤ F/r^20 by positivity)
    rw [show F*r^20*(F/r^20) = F^2 by field_simp] at hb
    exact hb.trans (le_mul_of_one_le_right (sq_nonneg _) h.denom)
  rw [loss,← mul_div_assoc,div_le_iff₀ (by positivity),← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg hw.le h.tpos.le) hh 2).trans
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.denom (by decide)) (by positivity)

end Slab

end PhaseChange

end

/-!
## Savings in each angular regime at the unit slab
-/

section

namespace PhaseChange
open Real

namespace Slab

variable {F k r D w l : ℝ} (h : Slab F k r D w l)
include h

lemma narrow_loss (hl : l ≤ F/k^1500) :
    r^24 * loss F r w l * k^500 ≤ F^2 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.loss_bound (by positivity)) (by positivity)) ?_
  unfold tolerance
  rcases max_choice l (F/r^20) with he|he
  · rw [he]
    calc
      _ ≤ r^24 * (F/k^1500)^2 * k^500 := by have := h.spin; gcongr
      _ = F^2 * (r^24*k^500 / k^3000) := by field_simp
      _ ≤ F^2 := by
        apply mul_le_of_le_one_right (sq_nonneg _)
        rw [div_le_one (by positivity)]
        exact le_trans (mul_le_mul_of_nonneg_right (h.powered_high 24) (by positivity))
          ((pow_add k (101*24) 500).symm.le.trans (h.large.power (by decide)))
  · rw [he,show r^24 * (F/r^20)^2 * k^500 = F^2 * (k^500/r^16) by field_simp]
    exact mul_le_of_le_one_right (sq_nonneg _)
      ((div_le_one (by positivity)).mpr ((h.large.power (by decide)).trans (h.powered_low 16)))

lemma aimed_loss : r^24 * loss F r w l * k^500 ≤ 2^4 * F^4 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  have ht := h.tpos
  have he := h.denom
  have hu : 0 ≤ loss F r w l := by
    have := h.wpos
    have := h.spin
    unfold loss
    positivity
  rcases h.narrow with hw|hl
  · have hb : (k^1500/4)^2 * loss F r w l ≤ F^4 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2) hu).trans h.normalized
    have hh : r^24*k^500 ≤ k^3000 :=
      le_trans (mul_le_mul_of_nonneg_right (h.powered_high 24) (by positivity))
        ((pow_add k (101*24) 500).symm.le.trans (h.large.power (by decide)))
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hh hu).trans (by
      rw [div_pow,← pow_mul] at hb
      linarith only [hb])
  · apply (h.narrow_loss hl).trans
    exact (pow_le_pow_right₀ h.large.one (by decide : 2 ≤ 4)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma low_speed (hw : w ≤ k^2) : l ≤ F/k^1500 := by
  have hk := h.large.kpos
  have hh : 4 < k^1498 := by
    have ht : (2:ℝ)^3 ≤ k^3 := pow_le_pow_left₀ (by norm_num) h.large.two _
    exact (show (4:ℝ) < 2^3 by norm_num).trans_le (ht.trans (h.large.power (by decide)))
  have he : k^2 < k^1500/4 := by
    rw [lt_div_iff₀ (by norm_num),show k^1500 = k^2*k^1498 from pow_add k 2 1498]
    exact mul_lt_mul_of_pos_left hh (by positivity)
  exact h.narrow.resolve_left (hw.trans_lt he).not_ge

lemma bounded_loss (hw : w ≤ k^2) : r^20 * (w^2 * loss F r w l) * k^496 ≤ F^2 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  have hw' := h.wpos
  have hs := h.spin
  have hu : 0 ≤ loss F r w l := by unfold loss; positivity
  refine le_trans ?_ (h.narrow_loss (h.low_speed hw))
  calc
    _ ≤ r^24 * ((k^2)^2 * loss F r w l) * k^496 := by have := h.one; gcongr; decide
    _ = _ := by ring

end Slab

end PhaseChange

end

/-!
## Scalar costs of the angular and targeting alternatives
-/

section

namespace PhaseChange
open Real

def angularShell (F r D w l B : ℝ) : Shell :=
  ⟨F*r^20,F*r^20,F*r^20,F/(r^20)^2,F/r^20,D,w,tolerance F r l,B,1⟩

def tubeShell (F r D w l Q : ℝ) : Shell :=
  ⟨F*r^20,Q,F*r^20,F/(r^20)^2,F/r^20,D,w-1,tolerance F r l,1,F*r^22/Q⟩

namespace Slab

variable {F k r D w l : ℝ} (h : Slab F k r D w l)
include h

lemma angle_raw {B : ℝ} (hb : 0 ≤ B) :
    slabRate F w l * (angularShell F r D w l B).Price F (k^2000) .incoming * (2^18*k) ≤
      2^23 * F^9 * k^22 * B / r^20 * (w^2 * loss F r w l) := by
  let L := tolerance F r l
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  have hw := h.wpos
  have hl := h.tpos
  have hs := h.spin
  have hd := h.size
  have hd' := h.dpos
  have ht : F+L ≤ 2*k^7 := by linarith only [h.twide,h.large.at_least (by decide : 1 ≤ 7)]
  have he : L+F/r^20 ≤ 2*L := by linarith only [show F/r^20 ≤ L from le_max_right _ _]
  have hm := min_le_left (F/r^20) L
  simp only [angularShell,Shell.Price,slabRate]
  calc
    _ ≤ F*w/(1+w*l)^3 * ((F*r^20)^2 * (2*k^7)^3 * B * (F*r^20) * (F*r^20) *
        F * w * (2*L)^2 * (F/r^20) * (F/(r^20)^2)^2) * (2^18*k) := by
      unfold L at ht he hm ⊢
      gcongr
    _ = _ := by unfold loss L; field_simp

lemma tube_raw {Q : ℝ} (hq : 0 < Q) (hw : 2 ≤ w) (i : Fin 3) (b : Bool) :
    slabRate F w l * (tubeShell F r D w l Q).Price F (k^2000) (.tube i b) * (2^18*k) ≤
      2^24 * F^11 * k^22 * (r^24 * loss F r w l) := by
  let L := tolerance F r l
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  have hw' := h.wpos
  have hl := h.tpos
  have hs := h.spin
  have hd := h.size
  have hd' := h.dpos
  have ht : F+L ≤ 2*k^7 := by linarith only [h.twide,h.large.at_least (by decide : 1 ≤ 7)]
  have he : L+F/r^20 ≤ 2*L := by linarith only [show F/r^20 ≤ L from le_max_right _ _]
  have hm := min_le_left (F/r^20) L
  have hh : w/2 ≤ w-1 := by linarith
  have hh' : 0 < w-1 := by linarith
  simp only [tubeShell,Shell.Price,slabRate]
  calc
    _ ≤ F*w/(1+w*l)^3 * ((F*r^20)^3 * (2*k^7)^3 * Q^2 * (F*r^20) *
        F * (2*L)^2 * (F*r^22/Q)^2 / (w/2) * (F/r^20) * (F/(r^20)^2)^2) * (2^18*k) := by
      unfold L at ht he hm ⊢
      gcongr
    _ = _ := by unfold loss L; field_simp

end Slab

end PhaseChange

end

/-!
## Power savings on the unit slab after charging the inward rate
-/

section

namespace PhaseChange
open Real

namespace Slab

variable {F k r D w l : ℝ} (h : Slab F k r D w l)
include h

lemma angular_budget :
    slabRate F w l * (angularShell F r D w l (F*r^19)).Price F (k^2000) .incoming *
      (2^18*k) ≤ 1 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  apply (h.angle_raw (by positivity)).trans
  calc
    _ ≤ 2^23 * F^9 * k^22 * (F*r^19) / r^20 * F^4 := by have := h.normalized; gcongr
    _ = 2^23 * F^14 * k^22 / r := by field_simp
    _ ≤ 1 := (div_le_one hr).mpr ((h.large.suppress (by decide)
      (by decide) (by decide)).trans h.lower)

lemma bounded_budget (hw : w ≤ k^2) :
    slabRate F w l * (angularShell F r D w l ((F*r^20)^2)).Price F (k^2000) .incoming *
      (2^18*k) ≤ 1 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  have hr := h.pos
  apply (h.angle_raw (sq_nonneg _)).trans
  calc
    _ = (2^23 * F^11 * k^22) * (r^20 * (w^2 * loss F r w l) * k^496) / k^496 := by
      field_simp
    _ ≤ (2^23 * F^11 * k^22) * F^2 / k^496 := by have := h.bounded_loss hw; gcongr
    _ = 2^23 * F^13 * k^22 / k^496 := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr
      (h.large.suppress (by decide) (by decide) (by decide))

lemma tube_budget {Q : ℝ} (hq : 0 < Q) (hw : 2 ≤ w) (i : Fin 3) (b : Bool) :
    slabRate F w l * (tubeShell F r D w l Q).Price F (k^2000) (.tube i b) *
      (2^18*k) ≤ 1 := by
  have hk := h.large.kpos
  have hf := h.large.pos
  apply (h.tube_raw hq hw i b).trans
  calc
    _ = 2^24 * F^11 * k^22 * (r^24 * loss F r w l * k^500) / k^500 := by field_simp
    _ ≤ 2^24 * F^11 * k^22 * (2^4 * F^4) / k^500 := by have := h.aimed_loss; gcongr
    _ = 2^28 * F^15 * k^22 / k^500 := by ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr
      (h.large.suppress (by decide) (by decide) (by decide))

end Slab

end PhaseChange

end

/-!
## All the radii of the unit-slab cells fit in the finite dyadic grid
-/

section

namespace PhaseChange
open Real

namespace Slab

variable {F k r D w l : ℝ} (h : Slab F k r D w l)
include h

lemma momentum_range : InRange k (F*r^20) :=
  h.large.times (by decide) h.vel (h.powered_high _)

lemma binary_range : InRange k (F/(r^20)^2) ∧ InRange k (F/r^20) := by
  constructor
  · rw [← pow_mul]
    exact h.large.ratio (by decide) (one_le_pow₀ h.one) (h.powered_high _)
  · exact h.large.ratio (by decide) h.vel (h.powered_high _)

lemma length_range : InRange k D := by
  have hh := h.length
  rw [← pow_mul] at hh
  exact h.large.between (by decide) (by decide : 1 ≤ 10000) hh (h.size.trans (h.large.at_least le_rfl))

lemma spin_range : InRange k (tolerance F r l) :=
  ⟨h.binary_range.2.1.trans (le_max_right _ _),h.twide.trans (h.large.power (by decide))⟩

lemma high_speed : F*r^20 ≤ k^(101*20+1) :=
  (mul_le_mul_of_nonneg_left (h.powered_high 20) h.large.pos.le).trans h.large.scaled

lemma angular_range {B : ℝ} (hb : B = F*r^19 ∨ B = (F*r^20)^2) :
    (angularShell F r D w l B).Bounded k := by
  have hf := h.large.one
  have hv := h.vel
  refine ⟨h.momentum_range,h.momentum_range,h.momentum_range,h.binary_range.1,
    h.binary_range.2,h.length_range,h.large.simple (by decide) h.speed
      (h.limit.trans h.high_speed),h.spin_range,?_,h.large.const_range⟩
  rcases hb with rfl|rfl
  · exact h.large.times (by decide) (one_le_pow₀ h.one) (h.powered_high _)
  · have hh := one_le_mul_of_one_le_of_one_le hf hv
    exact h.large.simple (by decide : (101*20+1)*2 ≤ 10000) (one_le_pow₀ hh)
      (by rw [pow_mul]; exact pow_le_pow_left₀ (zero_le_one.trans hh) h.high_speed _)

lemma tube_range {Q : ℝ} (hl : 1 ≤ Q) (hu : Q ≤ F*r^20) (hw : 2 ≤ w) :
    (tubeShell F r D w l Q).Bounded k := by
  have hh := h.large.simple (by decide) hl (hu.trans h.high_speed)
  have he : w-1 ≤ k^(101*20+1) := (sub_le_self w zero_le_one).trans (h.limit.trans h.high_speed)
  refine ⟨h.momentum_range,hh,h.momentum_range,h.binary_range.1,h.binary_range.2,
    h.length_range,h.large.simple (by decide) (by change 1 ≤ w-1; linarith) he,h.spin_range,h.large.const_range,?_⟩
  have hp := one_le_mul_of_one_le_of_one_le h.large.one (one_le_pow₀ (n := 22) h.one)
  change InRange k (F*r^22/Q)
  refine h.large.between (by decide : 101*20+1 ≤ 10000) (by decide : 101*22+1 ≤ 10000) ?_ ?_
  · have hq : 0 < Q := by linarith
    have := hu.trans h.high_speed
    gcongr
  · exact (div_le_self (zero_le_one.trans hp) hl).trans
      ((mul_le_mul_of_nonneg_left (h.powered_high 22) h.large.pos.le).trans h.large.scaled)

end Slab

end PhaseChange

end

/-!
## Tube axis and edge selection in arbitrary exterior coordinates

Subtracting a constant position and velocity from all three centers
preserves both differences in the aiming test.
-/

section

namespace PhaseChange
open Real

lemma diagonal_exterior (a b : PairMass) (e : Arrangement) (w : PairPhase) :
    exterior a b e (fun _ => w) = (w,0) := by
  simp only [exterior_apply,PairMass.combine,PairMass.relative,PairMass.center,
    sub_self,smul_zero,add_zero]
  rfl

lemma axis_exterior (m : Masses) (e : Arrangement) (z : Centers) (i : Fin 3) :
    axis m e i (exterior (firstOuter m .triple e) (lastOuter m .triple e) e z).2 =
      z i - z 0 := by
  let a := firstOuter m .triple e
  let b := lastOuter m .triple e
  let l := exterior a b e
  have he : l.symm (0,(l z).2) = z - fun _ => (l z).1 := by
    apply l.injective
    rw [l.apply_symm_apply,map_sub,show l (fun _ => (l z).1) = ((l z).1,0) from
      diagonal_exterior _ _ _ _]
    exact Prod.ext (sub_self _).symm (sub_zero _).symm
  change (l.symm (0,(l z).2)) i - (l.symm (0,(l z).2)) 0 = _
  rw [he,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]

def singlesFirst : Arrangement := (Equiv.swap 0 2).trans (Equiv.swap 1 2)

def edgeOrder : Fin 3 → Arrangement :=
  ![singlesFirst,Equiv.refl _,Equiv.swap 1 2]

def tripleCenters (X : System) (m : Masses) (t : ℝ) : Centers :=
  ![((X.cluster m).q t,(X.cluster m).u t),(X.left.q t,X.left.u t),(X.right.q t,X.right.u t)]

def outerData (m : Masses) (h : Grouping) (e : Arrangement) (z : Centers) :=
  (exterior (firstOuter m h e) (lastOuter m h e) e z).2

lemma outer_edge (X : System) (m : Masses) (t : ℝ) (i : Fin 3) :
    (outerData m .triple (edgeOrder i) (tripleCenters X m t)).2.1.1 =
      (X.edge m i).q t := by
  fin_cases i <;> rfl

lemma singles_spin (X : System) (m : Masses) (t : ℝ) :
    let o := outerData m .triple singlesFirst (tripleCenters X m t)
    ‖spin o.2.1.1 o.2.1.2‖ = m.outer.μ * ‖X.out.orbitSpin t‖ := by
  change ‖spin (X.out.q t) (m.outer.μ • X.out.u t)‖ = _
  rw [spin_smul_right,norm_smul,Real.norm_of_nonneg m.outer.μ_pos.le]
  rfl

lemma near_edge (X : System) (m : Masses) (t : ℝ) :
    ∃ e : Arrangement, ‖(outerData m .triple e (tripleCenters X m t)).2.1.1‖ = X.clearance₃ m t := by
  obtain ⟨i,hi⟩ := X.edge_at m t
  exact ⟨edgeOrder i,by rw [outer_edge]; exact hi⟩

end PhaseChange

end

/-!
## Position and momentum bounds for all six outer orders
-/

section

namespace PhaseChange
open Real

structure OuterBound (o : Exterior) (P R V : ℝ) : Prop where
  last : ‖o.1‖ ≤ R
  first : ‖o.2.1.1‖ ≤ P
  fstMom : ‖o.2.1.2‖ ≤ V
  sndMom : ‖o.2.2‖ ≤ V

def OuterScale (m : Masses) (U F : ℝ) :=
  ∀ h e, (firstOuter m h e).μ*(2*U) ≤ F ∧ (lastOuter m h e).μ*(2*U) ≤ F

lemma outer_scale_eventually (m : Masses) (U : ℝ) :
    ∀ᶠ F in atTop, OuterScale m U F := by
  have he (h : Grouping) : ∀ᶠ F : ℝ in atTop, ∀ e,
      (firstOuter m h e).μ*(2*U) ≤ F ∧ (lastOuter m h e).μ*(2*U) ≤ F :=
    eventually_all.mpr fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
  filter_upwards [he .triple,he .two] with F h₁ h₂ h
  cases h <;> assumption

variable {F P R V U : ℝ} {m : Masses} {e : Arrangement} {z : Centers} {h : Grouping}

lemma outer_bound (hc : OuterScale m U F) (hv : 0 ≤ V)
    (hq : ∀ i, ‖(z i).1‖ ≤ R) (hu : ∀ i, ‖(z i).2‖ ≤ U*V)
    (hr : 2*R ≤ F*V) (hp : ‖(outerData m h e z).2.1.1‖ ≤ P) :
    OuterBound (outerData m h e z) P (F*V) (F*V) := by
  let a := firstOuter m h e
  let b := lastOuter m h e
  have hg (p : PairMass) (hh : p.μ*(2*U) ≤ F) {x y : Space}
      (hx : ‖x‖ ≤ U*V) (hy : ‖y‖ ≤ U*V) :
      ‖p.μ • (y-x)‖ ≤ F*V := by
    rw [norm_smul,Real.norm_of_nonneg p.μ_pos.le]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le_of_le hy hx) p.μ_pos.le).trans
    linarith only [mul_le_mul_of_nonneg_right hh hv]
  refine ⟨?_,hp,hg a (hc h e).1 (hu _) (hu _),
    hg b (hc h e).2 (a.center_norm (hu _) (hu _)) (hu _)⟩
  rw [two_mul] at hr
  exact (norm_sub_le_of_le (hq (e 2)) (a.center_norm (hq (e 0)) (hq (e 1)))).trans hr

lemma wide_bound (hc : OuterScale m U F) (hv : 0 ≤ V)
    (hq : ∀ i, ‖(z i).1‖ ≤ R) (hu : ∀ i, ‖(z i).2‖ ≤ U*V)
    (hr : 2*R ≤ F*V) :
    OuterBound (outerData m h e z) (F*V) (F*V) (F*V) := by
  refine outer_bound hc hv hq hu hr ?_
  rw [two_mul] at hr
  exact (norm_sub_le_of_le (hq (e 1)) (hq (e 0))).trans hr

lemma center_speed {X : System} {t : ℝ} (hs : X.OuterSpeeds m U t) :
    ∀ i, ‖(tripleCenters X m t i).2‖ ≤ U := by
  intro i
  fin_cases i
  · exact hs.triple
  · exact hs.left
  · exact hs.right

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) {q u : ℝ → Config ι} {t : ℝ}

lemma labeled_positions (hq : ‖q t‖ ≤ R) (h : Grouping) :
    ∀ i, ‖((hierarchy (labelMasses M hm p) h (pack p (q t,u t))).1 i).1‖ ≤ R := by
  let m := labelMasses M hm p
  have hh (i : Fin 5) := (norm_le_pi_norm (q t) (p i)).trans hq
  intro i
  cases h <;> fin_cases i
  · exact m.triple.center_norm (m.pair.center_norm (hh 0) (hh 1)) (hh 2)
  · exact hh 3
  · exact hh 4
  · exact m.pair.center_norm (hh 0) (hh 1)
  · exact hh 2
  · exact m.outer.center_norm (hh 3) (hh 4)

lemma triple_position (hq : ‖q t‖ ≤ R) :
    ∀ i, ‖(tripleCenters (labeled q u p) (labelMasses M hm p) t i).1‖ ≤ R :=
  labeled_positions hm p hq .triple

end PhaseChange

end

/-!
## Uniform free-center and invariant windows for every hierarchy
-/

section

namespace PhaseChange
open Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

def centerRadius (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E : ℝ) :=
  (E*((∑ i, M i)*E) + (∑ i, M i)*E)/(labelMasses M hm p).total

def CenterCap (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E F : ℝ) :=
  E ≤ F ∧ centerRadius hm p E ≤ F ∧
  E + (labelMasses M hm p).total * centerRadius hm p E ^ 2 ≤ F

lemma center_cap_eventually (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E : ℝ) :
    ∀ᶠ F in atTop, CenterCap hm p E F :=
  (eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))

structure Common (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (a : FullPhase ι) (F : ℝ) : Prop where
  energy : |totalEnergy M a.1 a.2| ≤ F
  center : ∀ h e, ‖(jacobi hm p h e a).1‖ ≤ F
  spin : ∀ h e, ‖totalSpin M a.1 a.2 -
    spinTerm (labelMasses M hm p).total (jacobi hm p h e a).1‖ ≤ F

lemma moment_norm (hm : ∀ i, 0 < M i) {z : Config ι} (hz : ‖z‖ ≤ E) :
    ‖moment M z‖ ≤ (∑ i, M i)*E := by
  rw [moment,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_of_nonneg (hm i).le]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm z i).trans hz) (hm i).le

lemma center_bound (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (h : Grouping) (e : Arrangement)
    (hz : Box M E (q 0,u 0)) (hr : Regular M q u (Icc 0 T)) (ht : t ∈ Icc 0 T) (he : T ≤ E) :
    ‖(jacobi hm p h e (q t,u t)).1‖ ≤ centerRadius hm p E := by
  have ht' := ht.2.trans he
  have he' := ht.1.trans ht'
  have hu := moment_norm hm (norm_prod_le_iff.mp hz.size).2
  have hq := moment_norm hm (norm_prod_le_iff.mp hz.size).1
  obtain ⟨hp,hv⟩ := center_coordinates hm p h e (q t,u t)
  let m := labelMasses M hm p
  let z := (jacobi hm p h e (q t,u t)).1
  have hm₀ : ‖m.total • z.2‖ ≤ (∑ i, M i)*E :=
    by rw [show m.total • z.2 = moment M (u t) from hv.symm,hr.conserve_momentum ht]; exact hu
  have hm₁ : ‖m.total • z.1‖ ≤ E*((∑ i, M i)*E) + (∑ i, M i)*E := by
    rw [show m.total • z.1 = moment M (q t) from hp.symm,hr.center_position ht]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact add_le_add (mul_le_mul ht' hu (norm_nonneg _) he') hq
  rw [norm_smul,Real.norm_of_nonneg m.total_pos.le] at hm₀ hm₁
  apply norm_prod_le_iff.mpr
  rw [centerRadius,le_div_iff₀' m.total_pos,le_div_iff₀' m.total_pos]
  exact ⟨hm₁,hm₀.trans (le_add_of_nonneg_left
    (mul_nonneg he' ((norm_nonneg _).trans hu)))⟩

lemma common (hc : CenterCap hm p E F)
    (hz : Box M E (q 0,u 0)) (hr : Regular M q u (Icc 0 T)) (ht : t ∈ Icc 0 T) (he : T ≤ E) :
    Common hm p (q t,u t) F := by
  have hh (h e) := center_bound hm p h e hz hr ht he
  refine ⟨?_,fun h e => (hh h e).trans hc.2.1,fun h e => ?_⟩
  · rw [hr.conserve_energy ht]
    exact hz.energy.trans hc.1
  · let m := labelMasses M hm p
    have hu := norm_prod_le_iff.mp (hh h e)
    refine (norm_sub_le _ _).trans (le_trans ?_ hc.2.2)
    rw [hr.conserve_spin ht,spinTerm,norm_smul,Real.norm_of_nonneg m.total_pos.le,sq]
    exact add_le_add hz.angular (mul_le_mul_of_nonneg_left ((norm_spin_le _ _).trans
      (mul_le_mul hu.1 hu.2 (norm_nonneg _) ((norm_nonneg _).trans hu.1))) m.total_pos.le)

end PhaseChange

end

/-!
## Pointwise criterion in the physical coordinates of a labeled system
-/

section

namespace PhaseChange
open Real

def outside (X : System) (m : Masses) (e : Arrangement) (t : ℝ) :=
  outerData m .triple e (tripleCenters X m t)

structure Core (X : System) (m : Masses) (t R N : ℝ) : Prop where
  length : ‖X.x.q t‖ ≤ R
  product : ‖X.x.q t‖ * ‖X.innerMomentum m t‖ ≤ N

def ChartCost (X : System) (m : Masses) (t F k : ℝ) (g : ENNReal) :=
  ∀ (e : Arrangement) (j : Test) (s : Shell) (a : ℝ), j.group = .triple →
    s.Bounded k → OuterBound (outside X m e t) s.Q s.R s.V → Core X m t s.r s.N →
    detail m e s F (k^2000) (outside X m e t) ((X.y m).q t) (X.momentum m t) (X.x.q t)
      (X.innerMomentum m t) j →
    aligned s ((X.y m).q t) (X.momentum m t) j →
    0 ≤ a → a * s.Price F (k^2000) j * (2^18*k) ≤ 1 → ENNReal.ofReal a ≤ g

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable [DecidableEq ι] {n : ℕ}

lemma chart_cost (h : Large F (scale n)) (hc : Common hm p (q t,u t) F) :
    ChartCost (labeled q u p) (labelMasses M hm p) t F (scale n)
      (cost hm F ((scale n)^2000) n (q t,u t)) := by
  intro e j s a hj hs ho hx hd ha hp hr
  have hh : (q t,u t) ∈ cell hm p e s F ((scale n)^2000) j := by
    simp only [cell,mem_ofPred_eq,hj]
    exact ⟨hc.center _ _,⟨hc.energy,hc.spin _ _,ho.last,ho.first,ho.fstMom,ho.sndMom,
      hx.length,hx.product⟩,hd⟩
  apply cost_pays hm p e h.pos (pow_pos h.kpos _) hs hh _ hp
  · cases j <;> first | exact hr | contradiction
  · rw [hj]
    exact ha

def doubleCenters (X : System) (m : Masses) (t : ℝ) : Centers :=
  ![((X.binary m).q t,(X.binary m).u t),(X.third.q t,X.third.u t),
    (m.outer.center (X.left.q t) (X.right.q t),m.outer.center (X.left.u t) (X.right.u t))]

def doubleOuter (X : System) (m : Masses) (e : Arrangement) (t : ℝ) :=
  outerData m .two e (doubleCenters X m t)

def secondMomentum (X : System) (m : Masses) (t : ℝ) := m.outer.μ • X.out.u t

structure OtherCore (X : System) (m : Masses) (t F v : ℝ) : Prop where
  positive : 0 < ‖X.out.q t‖
  length : v^2*‖X.out.q t‖ ≤ F
  energy : ‖secondMomentum X m t‖^2 * ‖X.out.q t‖ ≤ F

lemma two_cost (h : Large F (scale n)) (hc : Common hm p (q t,u t) F)
    {D : ℝ} (hl : 1/((scale n)^2000)^2 ≤ D) (hu : D ≤ (scale n)^3000)
    (X : System) (hX : X = labeled q u p) (m : Masses) (hm' : m = labelMasses M hm p)
    (e : Arrangement)
    (ho : OuterBound (doubleOuter X m e t) (F*D) (F*(scale n)^2000) (F*(scale n)^2000))
    (hx : Core X m t (F/((scale n)^2000)^2) (F/(scale n)^2000))
    (hy : OtherCore X m t F ((scale n)^2000)) :
    ENNReal.ofReal (directRate F ((scale n)^2000) D *
      (1+‖secondMomentum X m t‖/(scale n)^2000)) ≤
      cost hm F ((scale n)^2000) n (q t,u t) := by
  subst X m
  refine double_paid hm p e (a := (q t,u t)) h hl hu ?_
  exact ⟨hc.center .two e,⟨hc.energy,hc.spin .two e,ho.last,ho.first,ho.fstMom,ho.sndMom,
    hx.length,hx.product⟩,hy.positive,hy.length,hy.energy⟩

end PhaseChange

end

/-!
## Paying the unit-size slab in a closest-pair chart
-/

section

namespace PhaseChange
open Real

def messengerSpeed (X : System) (m : Masses) (t : ℝ) := 1 + ‖X.momentum m t‖

structure UnitSlab (X : System) (m : Masses) (t F k r : ℝ) : Prop where
  dims : Slab F k r ‖(X.y m).q t‖ (messengerSpeed X m t) ‖X.rotation m t‖
  outer : ∀ e, OuterBound (outside X m e t) (F*r^20) (F*r^20) (F*r^20)
  binary : Core X m t (F/(r^20)^2) (F/r^20)
  rate : -X.rate m t ≤ F*messengerSpeed X m t

def Angular (X : System) (m : Masses) (t F r : ℝ) :=
  m.outer.μ * ‖X.out.orbitSpin t‖ ≤ F*r^19

def Target (X : System) (m : Masses) (t F r : ℝ) :=
  ∃ (i : Fin 3) (b : Bool),
    let z := tripleCenters X m t
    (z i - z 0).1 ≠ 0 ∧ aimed (z i - z 0).1 (z i - z 0).2 (X.momentum m t)
      (slope m b) (F*r^22/X.clearance₃ m t)

variable {X : System} {m : Masses} {t F k r : ℝ} {g : ENNReal}
namespace UnitSlab
variable (h : UnitSlab X m t F k r)
include h

lemma pays_rate :
    inward X m t ≤ ENNReal.ofReal (slabRate F (messengerSpeed X m t) ‖X.rotation m t‖) := by
  apply ENNReal.ofReal_le_ofReal
  rw [slabRate,div_eq_inv_mul,← one_div]
  exact mul_le_mul_of_nonneg_left h.rate (by unfold incomingWeight; positivity)

lemma angular_paid (hc : ChartCost X m t F k g)
    (ht : Angular X m t F r ∨ messengerSpeed X m t ≤ k^2) :
    inward X m t ≤ g := by
  let w := messengerSpeed X m t
  let D := ‖(X.y m).q t‖
  let l := ‖X.rotation m t‖
  let o := outside X m singlesFirst t
  have he := h.outer singlesFirst
  have hs := h.dims
  have hh (B : ℝ) (hb : B = F*r^19 ∨ B = (F*r^20)^2) (ho : ‖spin o.2.1.1 o.2.1.2‖ ≤ B)
      (hp : slabRate F w l * (angularShell F r D w l B).Price F (k^2000) .incoming *
        (2^18*k) ≤ 1) : inward X m t ≤ g := by
    refine h.pays_rate.trans (hc singlesFirst .incoming _ _ rfl (hs.angular_range hb)
      he h.binary ?_ rfl ?_ hp)
    · exact ⟨ho,half_le_self (norm_nonneg _),le_rfl,le_add_of_nonneg_left zero_le_one,
        le_max_left _ _⟩
    · have := hs.large.pos
      unfold slabRate messengerSpeed
      positivity
  rcases ht with ha|hb
  · have hh' : ‖spin o.2.1.1 o.2.1.2‖ ≤ F*r^19 := (singles_spin X m t).le.trans ha
    exact hh _ (Or.inl rfl) hh' hs.angular_budget
  · have hh' : ‖spin o.2.1.1 o.2.1.2‖ ≤ (F*r^20)^2 := by
      rw [sq]
      exact (norm_spin_le _ _).trans (mul_le_mul he.first he.fstMom (norm_nonneg _)
        ((norm_nonneg _).trans he.first))
    exact hh _ (Or.inr rfl) hh' (hs.bounded_budget hb)

lemma tube_paid (hc : ChartCost X m t F k g) (ht : Target X m t F r)
    (hw : 2 ≤ messengerSpeed X m t) (hq : 1 ≤ X.clearance₃ m t) :
    inward X m t ≤ g := by
  obtain ⟨i,b,hn,ha⟩ := ht
  obtain ⟨e,he⟩ := near_edge X m t
  let Q := X.clearance₃ m t
  let w := messengerSpeed X m t
  let o := outside X m e t
  have ho := h.outer e
  have hu : Q ≤ F*r^20 := he.symm.le.trans ho.first
  have hb : OuterBound o Q (F*r^20) (F*r^20) := ⟨ho.last,he.le,ho.fstMom,ho.sndMom⟩
  have hh : axis m e i o = tripleCenters X m t i - tripleCenters X m t 0 :=
    axis_exterior _ _ _ _
  have hs := h.dims
  have hv : w-1 = ‖X.momentum m t‖ := add_sub_cancel_left _ _
  have hq' := zero_lt_one.trans_le hq
  refine h.pays_rate.trans (hc e (.tube i b) _ _ rfl (hs.tube_range hq hu hw)
    hb h.binary ?_ hv ?_ (hs.tube_budget hq' hw i b))
  · exact ⟨by rw [show outside X m e t = o from rfl,hh]; exact hn,
      by rw [show outside X m e t = o from rfl,hh]; exact ha,norm_pos_iff.mp hs.dpos,le_rfl,
      by change (w-1)/2 ≤ _; rw [hv]; exact half_le_self (norm_nonneg _),hv.ge,le_max_left _ _⟩
  · have := hs.large.pos
    unfold slabRate messengerSpeed
    positivity

end UnitSlab

end PhaseChange

end

/-!
## Both instantaneous slab payments at the same effective speed
-/

section

namespace PhaseChange
open Real

structure Envelope (X : System) (m : Masses) (t F k V : ℝ) : Prop where
  large : Large F k
  one : 1 ≤ V
  upper : V ≤ k^2001
  length : 1/(k^2000)^2 ≤ ‖(X.y m).q t‖
  size : ‖(X.y m).q t‖ ≤ F
  speed : messengerSpeed X m t ≤ F*V
  edge : ∀ i, X.edgeRate m i t ≤ F*V
  outer : ∀ e, OuterBound (outside X m e t) (F*V) (F*V) (F*V)
  binary : Core X m t (F/V^2) (F/V)
  rate : 1 ≤ X.size m t → -X.rate m t ≤ F*messengerSpeed X m t

variable {X : System} {m : Masses} {t F k r K V : ℝ} {g : ENNReal}
namespace Envelope

lemma edge_paid (h : Envelope X m t F k V) (hc : ChartCost X m t F k g)
    (hl : ‖X.rotation m t‖ ≤ F/k^1500) (hq : X.clearance₃ m t ≤ 2*k^800) (i : Fin 3) :
    ENNReal.ofReal (X.edgeRate m i t / k^800) ≤ g := by
  obtain ⟨e,he⟩ := near_edge X m t
  have hh := h.outer e
  have hk := h.large.kpos
  have hf := h.large.pos
  have hv := h.one
  have hs : ‖(outside X m e t).2.1.1‖ ≤ F*k^800 :=
    he.le.trans (hq.trans (mul_le_mul_of_nonneg_right h.large.fixed (by positivity)))
  have hb : OuterBound (outside X m e t) (F*k^800) (F*V) (F*V) :=
    ⟨hh.last,hs,hh.fstMom,hh.sndMom⟩
  have hm : ‖X.momentum m t‖ ≤ F*V := (le_add_of_nonneg_left zero_le_one).trans h.speed
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h.edge i) (by positivity))).trans ?_
  refine hc e .incoming _ _ rfl (edge_range h.large hv h.upper h.length h.size) hb h.binary
    ?_ rfl (by positivity) (edge_budget h.large hv h.upper h.length h.size)
  exact ⟨(norm_spin_le _ _).trans (mul_le_mul hs hh.fstMom (norm_nonneg _)
    ((norm_nonneg _).trans hs)),half_le_self (norm_nonneg _),le_rfl,hm,hl⟩

lemma slab (h : Envelope X m t F k (r^20)) (hr : k^39 ≤ r) (hu : r ≤ k^101)
    (hs : 1 ≤ X.size m t) (hl : ‖X.rotation m t‖ ≤ k^7)
    (hn : k^1500/4 ≤ ‖X.momentum m t‖ ∨ ‖X.rotation m t‖ ≤ F/k^1500) :
    UnitSlab X m t F k r :=
  ⟨⟨h.large,hr,hu,h.length,h.size,le_add_of_nonneg_right (norm_nonneg _),h.speed,
    norm_nonneg _,hl,hn.imp_left fun hh => hh.trans (le_add_of_nonneg_left zero_le_one)⟩,
    h.outer,h.binary,h.rate hs⟩

theorem pays (h : Envelope X m t F k (r^20)) (hr : k^39 ≤ r) (hu : r ≤ k^101)
    (hc : ChartCost X m t F k g) (hf : 2*K ≤ F)
    (history : 1 ≤ X.size m t → UnitSlab X m t F k r → X.rate m t < 0 → k^2 < messengerSpeed X m t →
      Angular X m t F r ∨ Target X m t F r) :
    Slabs X m (k^800) K (k^1500) (k^7) t g := by
  intro hi _
  have hn := div_le_div_of_nonneg_right hf (pow_nonneg h.large.kpos.le 1500)
  constructor
  · intro hl hs hd hh
    have hu' := h.slab hr hu hs hl (hh.imp_right fun h' => h'.trans hn)
    rcases le_or_gt (messengerSpeed X m t) (k^2) with hw|hw
    · exact hu'.angular_paid hc (Or.inr hw)
    rcases history hs hu' hd hw with ha|ha
    · exact hu'.angular_paid hc (Or.inl ha)
    have h₂ : 2 ≤ k^2 := h.large.two.trans (by simpa using h.large.power (by decide : 1 ≤ 2))
    exact hu'.tube_paid hc ha (h₂.trans hw.le) ((one_le_pow₀ h.large.base).trans hi.gap)
  · exact fun hl hq i _ => h.edge_paid hc (hl.trans hn) hq i

end Envelope

end PhaseChange

end

end TruthMines.FiveBody
