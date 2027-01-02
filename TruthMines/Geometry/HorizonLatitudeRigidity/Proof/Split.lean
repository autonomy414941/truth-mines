/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Geometry.HorizonLatitudeRigidity.Statement
import TruthMines.Geometry.HorizonLatitudeRigidity.Proof.Cap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set
open scoped ContDiff
namespace TruthMines.Geometry.HorizonLatitudeRigidity

/- The flux difference after optimizing the two electromagnetic constants.
Use signed coordinate length d = pole - cut. -/
private theorem difference (m : Data) (c s t k : ℝ) (hd : s-c ≠ 0)
    (hs : m.F s = 0) (hp : m.p s = -s) :
    let d := s-c
    let M := ((1+t*d)*m.E s-k*d*m.B s-m.E c)/d
    let N := ((1+t*d)*m.B s+k*d*m.E s-m.B c)/d
    let D := (m.E c-m.E s)^2 + (m.B c-m.B s)^2
    flux m c t k M N s - flux m c t k M N c =
      s*((1+t*d)^2+(k*d)^2) + m.p c - t*(m.F c+D) - D/d -
      2*k*(m.J s-m.J c-(m.E s*m.B c-m.B s*m.E c)) := by
  dsimp only [flux]
  rw [hs, hp]
  simp only [sub_self, mul_zero, zero_mul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
  field_simp
  ring

private theorem optimize (s d F D W p : ℝ) (hd : d ≠ 0) (hs : s = -1 ∨ s = 1) :
    let t := (s*(F+D)-2*d)/(2*d^2)
    let k := s*W/d^2
    s*((1+t*d)^2+(k*d)^2) + p - t*(F+D) - D/d - 2*k*W =
      p + F/d - s*((F+D)^2+4*W^2)/(4*d^2) := by
  dsimp
  rcases hs with rfl|rfl <;> field_simp <;> ring

private theorem best (m : Data) (c s : ℝ) (hc : c ∈ Ioo (-1:ℝ) 1)
    (hs : s = -1 ∨ s = 1) :
    let D := (m.E c-m.E s)^2 + (m.B c-m.B s)^2
    let W := m.J s-m.J c-(m.E s*m.B c-m.B s*m.E c)
    ∃ t k M N, flux m c t k M N s - flux m c t k M N c =
      m.p c + m.F c/(s-c) - s*((m.F c+D)^2+4*W^2)/(4*(s-c)^2) := by
  intro D W
  have hd : s-c ≠ 0 := by rcases hs with rfl|rfl <;> linarith [hc.1,hc.2]
  have hz : m.F s = 0 := hs.elim (fun h => h ▸ m.axis.1) (fun h => h ▸ m.axis.2.1)
  have hp : m.p s = -s := by
    rcases hs with rfl|rfl
    · simp [m.axis.2.2.1]
    exact m.axis.2.2.2
  let t := (s*(m.F c+D)-2*(s-c))/(2*(s-c)^2)
  let k := s*W/(s-c)^2
  exact ⟨t,k, ((1+t*(s-c))*m.E s-k*(s-c)*m.B s-m.E c)/(s-c),
    ((1+t*(s-c))*m.B s+k*(s-c)*m.E s-m.B c)/(s-c),
    (difference m c s t k hd hz hp).trans (optimize s (s-c) (m.F c) D W (m.p c) hd hs)⟩

public theorem split_bound (m : Data) (h : Stable m) (c : ℝ) (hc : c ∈ Ioo (-1:ℝ) 1) :
    let F := m.F c
    let e := m.E 1
    let b := m.B 1
    let E := m.E c
    let B := m.B c
    let j := m.J 1
    let J := m.J c
    let I := e*B-b*E
    ((F+(E+e)^2+(B+b)^2)^2+4*(j+J-I)^2) * (1-c)^2 +
    ((F+(E-e)^2+(B-b)^2)^2+4*(j-J-I)^2) * (1+c)^2 ≤ 8*F*(1-c^2) := by
  obtain ⟨t,k,M,N,hl⟩ := best m c (-1) hc (Or.inl rfl)
  obtain ⟨t',k',M',N',hr⟩ := best m c 1 hc (Or.inr rfl)
  obtain ⟨u,su,hu,hlu⟩ := cap m c t k M N (-1) c le_rfl hc.2.le hc.1.le
  obtain ⟨v,sv,hv,hrv⟩ := cap m c t' k' M' N' c 1 hc.1.le le_rfl hc.2.le
  have h0 := h c hc u v su sv (hu.trans hv.symm)
  have h1 : flux m c t k M N (-1) - flux m c t k M N c ≤
      flux m c t' k' M' N' 1 - flux m c t' k' M' N' c := by
    linarith only [h0,hlu,hrv]
  rw [hl,hr,m.centered.1,m.centered.2.1,m.centered.2.2,
    show (-1:ℝ)-c = -(1+c) by ring] at h1
  have ha : 0 < 1+c := by linarith [hc.1]
  have hb : 0 < 1-c := by linarith [hc.2]
  simp only [even_two.neg_pow, div_neg] at h1
  field_simp at h1
  dsimp only
  linarith only [h1]


set_option maxHeartbeats 1200000 in
private theorem square_completion (F E B e b j J k t : ℝ) (ht : 0 < t)
    (hc : k^2 + t^2 = 1)
    (hs : (1-k)*((F+(E+e)^2+(B+b)^2)^2+4*(j+J-(e*B-b*E))^2) +
      (1+k)*((F+(E-e)^2+(B-b)^2)^2+4*(j-J-(e*B-b*E))^2) ≤ 8*F*t) :
    let q := e ^ 2 + b ^ 2
    let H := 1 + t * q
    let X := F + (E - k * e) ^ 2 + (B - k * b) ^ 2 + t ^ 2 * q
    let I := e * B - b * E
    H * ((X - 2 * t) ^ 2 + 4 * (J - k * (j - I)) ^ 2) +
      4 * t * ((H * E - k * e + t * j * b) ^ 2 +
        (H * B - k * b - t * j * e) ^ 2) ≤
      4 * t ^ 2 * (1 - j ^ 2 - q ^ 2) := by
  intro q H X I
  have hX : X = F + E^2 + B^2 + q - 2*k*(E*e+B*b) := by
    unfold X q
    linear_combination (e^2+b^2) * hc
  rw [hX]
  have hp : 0 ≤ H/2 := by unfold H q; positivity
  have hh := mul_le_mul_of_nonneg_left hs hp
  have ha := congrArg (fun r => 4 * (H * (q*(B^2+E^2) - 2*j*I + j^2) + t*q) * r) hc
  dsimp only [H,q,I] at ha hh ⊢
  linear_combination hh + ha

public theorem latitude_rigidity_proof : Claim.latitude_rigidity := by
  intro m h x hx
  have h1 : 0 < 1+x^2 := by positivity
  have h2 : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
  apply square_completion _ _ _ _ _ _ _ _ _ (div_pos h2 h1)
  · field_simp
    ring
  · have hb := split_bound m h x hx
    dsimp only at hb
    field_simp
    linarith only [hb]

/-- A charged extremal round sphere witnesses non-vacuity. -/
private noncomputable def round : Data where
  F := fun x => 1 - x^2
  p := fun x => -x
  rot := fun _ => 0
  E := fun x => x
  B := fun _ => 0
  J := fun _ => 0
  regF := by fun_prop
  regp := by fun_prop
  regrot := by fun_prop
  regE := by fun_prop
  regB := by fun_prop
  regJ := by fun_prop
  pos := fun x hx => by nlinarith [hx.1,hx.2]
  metric := by
    intro x _
    simpa using! (((hasDerivAt_id' x).pow 2).const_sub 1)
  momentum := by intro x _; simp; exact hasDerivAt_const _ _
  axis := by norm_num
  centered := by norm_num

private theorem nonvacuous : Stable round := by
  have pos (a b : ℝ) (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 1) (u : ℝ → ℝ) :
      0 ≤ energy round u a b := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    have h : 0 ≤ 1-x^2 := by nlinarith [ha.trans hx.1, hx.2.trans hb]
    change 0 ≤ (1-x^2) * deriv u x ^ 2 -
      (deriv (fun z : ℝ => -z) x + (1-x^2) * (0:ℝ)^2 +
        deriv (fun z : ℝ => z) x ^ 2 + deriv (fun _ : ℝ => (0:ℝ)) x ^ 2) * u x ^ 2
    simpa using (mul_nonneg h (sq_nonneg (deriv u x)))
  intro c hc u v _ _ _
  exact add_nonneg (pos _ _ hc.1.le le_rfl hc.2.le u) (pos _ _ hc.2.le hc.1.le le_rfl v)

end TruthMines.Geometry.HorizonLatitudeRigidity
