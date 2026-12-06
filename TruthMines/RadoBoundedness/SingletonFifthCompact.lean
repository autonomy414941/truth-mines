module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# A rational interval proof on the middle range of coefficient ratios

The four charts below have positive coordinates in the unit square. Their
hypotheses express the order and size conditions together with the inequality
forced by the two logarithmic scales. Rational bisection verifies the same
homogeneous degree-twelve inequality on all four charts.
-/

public section

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

namespace SingletonFifthCompact

private abbrev Interval := ℚ × ℚ

private structure Encl (I : Interval) (x : ℝ) : Prop where
  nonneg : 0 ≤ I.1
  lo : (I.1 : ℝ) ≤ x
  hi : x ≤ (I.2 : ℝ)

private inductive E where
  | lit (n : ℕ)
  | q | z
  | add (u v : E)
  | mul (u v : E)
  | gap (u v : E)
  | pow (u : E) (n : ℕ)
private instance : Add E := ⟨E.add⟩
private instance : Mul E := ⟨E.mul⟩
private instance : HPow E ℕ E := ⟨E.pow⟩
private instance (n : ℕ) : OfNat E n := ⟨.lit n⟩

private def range (q z : Interval) : E → Interval
  | .lit n => (n,n)
  | .q => q
  | .z => z
  | .add a b => let x := range q z a; let y := range q z b; (x.1+y.1,x.2+y.2)
  | .mul a b => let x := range q z a; let y := range q z b; (x.1*y.1,x.2*y.2)
  | .gap a b => let x := range q z a; let y := range q z b; (0,max (x.2-y.1) (y.2-x.1))
  | .pow a n => let x := range q z a; (x.1^n,x.2^n)

private noncomputable def value (q z : ℝ) : E → ℝ
  | .lit n => n
  | .q => q
  | .z => z
  | .add a b => value q z a + value q z b
  | .mul a b => value q z a * value q z b
  | .gap a b => |value q z a - value q z b|
  | .pow a n => value q z a ^ n

private theorem vadd (q z : ℝ) (a b : E) : value q z (a+b) = value q z a + value q z b := rfl
private theorem vmul (q z : ℝ) (a b : E) : value q z (a*b) = value q z a * value q z b := rfl
private theorem vpow (q z : ℝ) (a : E) (n : ℕ) : value q z (a^n) = value q z a ^ n := rfl
private theorem vnum (q z : ℝ) (n : ℕ) : value q z (OfNat.ofNat n) = (n:ℝ) := rfl

private theorem range_sound {I J : Interval} {q z : ℝ} (hq : Encl I q) (hz : Encl J z)
    (e : E) : Encl (range I J e) (value q z e) := by
  induction e with
  | lit n => simp only [range,value]; exact ⟨by positivity,by norm_num,by norm_num⟩
  | q => exact hq
  | z => exact hz
  | add a b ha hb =>
    refine ⟨add_nonneg ha.nonneg hb.nonneg,?_,?_⟩
    · simpa only [range,value,Rat.cast_add] using add_le_add ha.lo hb.lo
    · simpa only [range,value,Rat.cast_add] using add_le_add ha.hi hb.hi
  | mul a b ha hb =>
    have ha0 : 0 ≤ value q z a := le_trans (by exact_mod_cast ha.nonneg) ha.lo
    have hb0 : 0 ≤ value q z b := le_trans (by exact_mod_cast hb.nonneg) hb.lo
    refine ⟨mul_nonneg ha.nonneg hb.nonneg,?_,?_⟩
    · simpa only [range,value,Rat.cast_mul] using
        mul_le_mul ha.lo hb.lo (by exact_mod_cast hb.nonneg) ha0
    · simpa only [range,value,Rat.cast_mul] using
        mul_le_mul ha.hi hb.hi hb0 (ha0.trans ha.hi)
  | gap a b ha hb =>
    refine ⟨le_rfl,by simpa only [range,value,Rat.cast_zero] using abs_nonneg (value q z a-value q z b),?_⟩
    simp only [range,value,Rat.cast_max,Rat.cast_sub]
    apply abs_le.mpr
    constructor
    · have := le_max_right
          (((range I J a).2:ℝ)-(range I J b).1) (((range I J b).2:ℝ)-(range I J a).1)
      linarith [ha.lo,hb.hi]
    · exact (sub_le_sub ha.hi hb.lo).trans (le_max_left _ _)
  | pow a n ha =>
    refine ⟨pow_nonneg ha.nonneg _,?_,?_⟩
    · simpa only [range,value,Rat.cast_pow] using
        pow_le_pow_left₀ (by exact_mod_cast ha.nonneg) ha.lo n
    · simpa only [range,value,Rat.cast_pow] using
        pow_le_pow_left₀ (by exact (show (0:ℝ)≤(range I J a).1 by exact_mod_cast ha.nonneg).trans ha.lo) ha.hi n

inductive Chart where
  | below | mixedSmall | mixedLarge | above
  deriving DecidableEq

private def coeff : Chart → E × E × E
  | .below => (.q^8,.z^2,1)
  | .mixedSmall | .mixedLarge => (.q^8*.z^3,1,.z^3)
  | .above => (.z^3,.q^3,.q^3*.z^3)

private def premises (chart : Chart) : List (E × E) :=
  let (a,b,c) := coeff chart
  [(c,8*a),(b,4*c),(a,b)] ++
    match chart with
    | .below => [(1,.q^5+.z)]
    | .mixedSmall => [(.q,.z),(1,.q^5+.z^3)]
    | .mixedLarge => [(.z,.q),(1,.z^5+.q^4)]
    | .above => [(1,.z^5+.q^3)]

private def sides (chart : Chart) : E × E :=
  let (a,b,c) := coeff chart
  (((a+b)*(.gap a c)*(.gap b c)*(.gap (a+b) c))^3,59*(a*b*c)^4)

private def ok (chart : Chart) (I J : Interval) : Bool :=
  (premises chart).any (fun (a,b) => decide ((range I J b).2 < (range I J a).1)) ||
  decide ((range I J (sides chart).1).2 ≤ (range I J (sides chart).2).1)

private theorem ok_sound {chart : Chart} {I J : Interval} {q z : ℝ}
    (hq : Encl I q) (hz : Encl J z)
    (hp : ∀ v ∈ premises chart, value q z v.1 ≤ value q z v.2)
    (h : ok chart I J = true) :
    value q z (sides chart).1 ≤ value q z (sides chart).2 := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨⟨a,b⟩, hv, bad⟩ := List.any_eq_true.mp h
    have he : (range I J b).2 < (range I J a).1 := of_decide_eq_true bad
    have hreal : ((range I J b).2:ℝ) < (range I J a).1 := by exact_mod_cast he
    exact False.elim ((not_lt_of_ge ((range_sound hq hz a).lo.trans
      ((hp _ hv).trans (range_sound hq hz b).hi))) hreal)
  · have he : (range I J (sides chart).1).2 ≤ (range I J (sides chart).2).1 := of_decide_eq_true h
    exact (range_sound hq hz _).hi.trans ((by exact_mod_cast he : ((range I J (sides chart).1).2:ℝ)
      ≤ (range I J (sides chart).2).1).trans (range_sound hq hz _).lo)

private def left (I : Interval) : Interval := (I.1,(I.1+I.2)/2)
private def right (I : Interval) : Interval := ((I.1+I.2)/2,I.2)

private theorem bisect {I : Interval} {x : ℝ} (h : Encl I x) :
    Encl (left I) x ∨ Encl (right I) x := by
  rcases le_total x (((I.1+I.2)/2:ℚ):ℝ) with hl | hr
  · exact Or.inl ⟨h.nonneg,h.lo,hl⟩
  · have hh : I.1 ≤ I.2 := by exact_mod_cast h.lo.trans h.hi
    exact Or.inr ⟨by dsimp only [right]; linarith [h.nonneg],hr,h.hi⟩

private def check (chart : Chart) : ℕ → Interval → Interval → Bool
  | 0,I,J => ok chart I J
  | n+1,I,J =>
    if ok chart I J then true
    else if I.2-I.1 ≥ J.2-J.1 then check chart n (left I) J && check chart n (right I) J
    else check chart n I (left J) && check chart n I (right J)

private theorem check_sound {chart : Chart} {n : ℕ} {I J : Interval} {q z : ℝ}
    (hq : Encl I q) (hz : Encl J z)
    (hp : ∀ v ∈ premises chart, value q z v.1 ≤ value q z v.2)
    (h : check chart n I J = true) :
    value q z (sides chart).1 ≤ value q z (sides chart).2 := by
  induction n generalizing I J with
  | zero => exact ok_sound hq hz hp h
  | succ n ih =>
    simp only [check] at h
    split at h
    · exact ok_sound hq hz hp (by assumption)
    · split at h
      · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
        exact (bisect hq).elim (fun hi => ih hi hz hl) (fun hi => ih hi hz hr)
      · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
        exact (bisect hz).elim (fun hi => ih hq hi hl) (fun hi => ih hq hi hr)

private def qRange : Chart → Interval
  | .above => (3/5,1)
  | _ => (3/4,1)
private def zRange : Chart → Interval
  | .below => (1/3,1)
  | _ => (3/5,1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked (c : Chart) : check c 20 (qRange c) (zRange c) = true := by
  cases c <;> decide +kernel

/-- The homogeneous expression controlled on each chart. -/
def Bound (a b c : ℝ) : Prop :=
  ((a+b)*|a-c| * |b-c| * |a+b-c|)^3 ≤ 59*(a*b*c)^4

theorem below {q z : ℝ} (hq : 3/4 ≤ q ∧ q ≤ 1) (hz : 1/3 ≤ z ∧ z ≤ 1)
    (hs : 1 ≤ 8*q^8) (ho : q^8 ≤ z^2) (hb : z^2 ≤ 4*1) (hc : 1 ≤ q^5+z) :
    Bound (q^8) (z^2) 1 := by
  have hi : Encl (qRange .below) q := ⟨by norm_num [qRange],by norm_num [qRange]; exact hq.1,
    by norm_num [qRange]; exact hq.2⟩
  have hj : Encl (zRange .below) z := ⟨by norm_num [zRange],by norm_num [zRange]; exact hz.1,
    by norm_num [zRange]; exact hz.2⟩
  have h := check_sound (chart:=.below) hi hj (by
    simp [premises,coeff,vpow,value, *]
    simpa using hb) (checked .below)
  simpa [sides,coeff,Bound,vadd,vmul,vpow,vnum,value] using h

theorem mixedSmall {q z : ℝ} (hq : 3/4 ≤ q ∧ q ≤ 1) (hz : 3/5 ≤ z ∧ z ≤ 1)
    (hs : z^3 ≤ 8*(q^8*z^3)) (ho : q^8*z^3 ≤ 1) (hb : 1 ≤ 4*z^3)
    (hr : q ≤ z) (hc : 1 ≤ q^5+z^3) :
    Bound (q^8*z^3) 1 (z^3) := by
  have hi : Encl (qRange .mixedSmall) q := ⟨by norm_num [qRange],by norm_num [qRange]; exact hq.1,
    by norm_num [qRange]; exact hq.2⟩
  have hj : Encl (zRange .mixedSmall) z := ⟨by norm_num [zRange],by norm_num [zRange]; exact hz.1,
    by norm_num [zRange]; exact hz.2⟩
  have h := check_sound (chart:=.mixedSmall) hi hj (by
    simp [premises,coeff,vpow,value, *]) (checked .mixedSmall)
  simpa [sides,coeff,Bound,vadd,vmul,vpow,vnum,value] using h

theorem mixedLarge {q z : ℝ} (hq : 3/4 ≤ q ∧ q ≤ 1) (hz : 3/5 ≤ z ∧ z ≤ 1)
    (hs : z^3 ≤ 8*(q^8*z^3)) (ho : q^8*z^3 ≤ 1) (hb : 1 ≤ 4*z^3)
    (hr : z ≤ q) (hc : 1 ≤ z^5+q^4) :
    Bound (q^8*z^3) 1 (z^3) := by
  have hi : Encl (qRange .mixedLarge) q := ⟨by norm_num [qRange],by norm_num [qRange]; exact hq.1,
    by norm_num [qRange]; exact hq.2⟩
  have hj : Encl (zRange .mixedLarge) z := ⟨by norm_num [zRange],by norm_num [zRange]; exact hz.1,
    by norm_num [zRange]; exact hz.2⟩
  have h := check_sound (chart:=.mixedLarge) hi hj (by
    simp [premises,coeff,vpow,value, *]) (checked .mixedLarge)
  simpa [sides,coeff,Bound,vadd,vmul,vpow,vnum,value] using h

theorem above {q z : ℝ} (hq : 3/5 ≤ q ∧ q ≤ 1) (hz : 3/5 ≤ z ∧ z ≤ 1)
    (hs : q^3*z^3 ≤ 8*z^3) (ho : z^3 ≤ q^3) (hb : q^3 ≤ 4*(q^3*z^3))
    (hc : 1 ≤ z^5+q^3) : Bound (z^3) (q^3) (q^3*z^3) := by
  have hi : Encl (qRange .above) q := ⟨by norm_num [qRange],by norm_num [qRange]; exact hq.1,
    by norm_num [qRange]; exact hq.2⟩
  have hj : Encl (zRange .above) z := ⟨by norm_num [zRange],by norm_num [zRange]; exact hz.1,
    by norm_num [zRange]; exact hz.2⟩
  have h := check_sound (chart:=.above) hi hj (by
    simp [premises,coeff,vpow,value, *]) (checked .above)
  simpa [sides,coeff,Bound,vadd,vmul,vpow,vnum,value] using h

end SingletonFifthCompact

end TruthMines.RadoBoundedness
