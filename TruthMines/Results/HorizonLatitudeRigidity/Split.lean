/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.HorizonLatitudeRigidity.Cap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set
namespace TruthMines.Results.HorizonLatitudeRigidity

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

end TruthMines.Results.HorizonLatitudeRigidity
