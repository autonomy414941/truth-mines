/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # The exact small-root two-box scalar iteration

The three spatial extensions use the small root of a two-bin
purity ratio. The final temporal doubling squares the actual
excited trace tail. The fixed point is established by continuity
and exact rational brackets, not postulated as a decimal. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

def twoBoxRatio (z:ℝ):ℝ:=2*z/(1+z^2)
def twoBoxPhi (z:ℝ):ℝ:=(1+z)^2/(1+z^2)
def twoBoxS (y:ℝ):ℝ:=(1+y)^4-1
def twoBoxRoot (y:ℝ):ℝ:=twoBoxS y/(1+Real.sqrt (1-(twoBoxS y)^2))
def twoBoxMultiplier (y:ℝ):ℝ:=(4+6*y+4*y^2+y^3)/(1+Real.sqrt (1-(twoBoxS y)^2))
def twoBoxG (y:ℝ):ℝ:=(twoBoxRoot (twoBoxRoot (twoBoxRoot y)))^2
def twoBoxFactor (y:ℝ):ℝ:=
  (twoBoxMultiplier y*twoBoxMultiplier (twoBoxRoot y)*twoBoxMultiplier (twoBoxRoot (twoBoxRoot y)))^2

theorem twoBoxPhi_eq (z:ℝ):twoBoxPhi z=1+twoBoxRatio z:=by
  unfold twoBoxPhi twoBoxRatio
  field_simp
  ring

theorem twoBoxRatio_strictMono : StrictMonoOn twoBoxRatio (Icc (0:ℝ) 1):=by
  intro a ha b hb hab
  unfold twoBoxRatio
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hprod:a*b≤a:=by simpa using mul_le_mul_of_nonneg_left hb.2 ha.1
  have H:0<(b-a)*(1-a*b):=mul_pos (sub_pos.mpr hab) (by linarith [hprod,hab.trans_le hb.2])
  nlinarith only [H]

theorem twoBoxPhi_strictMono : StrictMonoOn twoBoxPhi (Icc (0:ℝ) 1):=by
  intro a ha b hb hab
  rw [twoBoxPhi_eq,twoBoxPhi_eq]
  exact add_lt_add_right (twoBoxRatio_strictMono ha hb hab) 1

theorem twoBoxS_nonneg {y:ℝ}(hy:0≤y):0≤twoBoxS y:=by
  unfold twoBoxS
  have := pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) (show (1:ℝ)≤1+y by linarith) 4
  norm_num at this
  linarith

theorem twoBoxS_strictMono : StrictMonoOn twoBoxS (Ici (0:ℝ)):=by
  intro a ha b hb hab
  unfold twoBoxS
  exact sub_lt_sub_right (pow_lt_pow_left₀ (by linarith : 1+a<1+b) (by linarith [show 0≤a from ha] : 0≤1+a) (by decide : 4≠0)) 1

theorem twoBoxS_small {y:ℝ}(hy:y∈Icc (0:ℝ) (1/10)):twoBoxS y≤1:=by
  have h:=pow_le_pow_left₀ (show 0≤1+y by linarith [hy.1])
    (show 1+y≤1+(1/10:ℝ) by linarith [hy.2]) 4
  unfold twoBoxS
  norm_num at h
  linarith

theorem twoBoxRoot_mem {y:ℝ}(h0:0≤twoBoxS y)(h1:twoBoxS y≤1):
    twoBoxRoot y∈Icc (0:ℝ) 1:=by
  unfold twoBoxRoot
  have hD:0<1+Real.sqrt (1-twoBoxS y^2):=by positivity
  exact ⟨div_nonneg h0 hD.le,(div_le_one hD).mpr (by linarith [Real.sqrt_nonneg (1-twoBoxS y^2)])⟩

theorem twoBoxRatio_root {y:ℝ}(h0:0≤twoBoxS y)(h1:twoBoxS y≤1):
    twoBoxRatio (twoBoxRoot y)=twoBoxS y:=by
  let s:=twoBoxS y
  let t:=Real.sqrt (1-s^2)
  have ht:0≤t:=Real.sqrt_nonneg _
  have hs:0≤1-s^2:=by
    change 0≤s at h0
    change s≤1 at h1
    nlinarith only [h0,h1,mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (by norm_num : 0≤(1:ℝ)) h0)]
  have ht2:t^2=1-s^2:=Real.sq_sqrt hs
  have hD:0<1+t:=by positivity
  have hd:0<(1+t)^2+s^2:=by positivity
  change 2*(s/(1+t))/(1+(s/(1+t))^2)=s
  calc
    _=2*s*(1+t)/((1+t)^2+s^2):=by field_simp
    _=s:=by
      rw [show (1+t)^2+s^2=2*(1+t) by nlinarith only [ht2]]
      field_simp

theorem twoBoxRoot_le_of_ratio {y b:ℝ}(hy:y∈Icc (0:ℝ) (1/10))
    (hb:b∈Icc (0:ℝ) 1)(h:twoBoxS y≤twoBoxRatio b):twoBoxRoot y≤b:=by
  by_contra! hlt
  have hh:=twoBoxRatio_strictMono hb (twoBoxRoot_mem (twoBoxS_nonneg hy.1) (twoBoxS_small hy)) hlt
  rw [twoBoxRatio_root (twoBoxS_nonneg hy.1) (twoBoxS_small hy)] at hh
  exact (not_lt_of_ge h) hh

theorem le_twoBoxRoot_of_ratio {y b:ℝ}(hy:y∈Icc (0:ℝ) (1/10))
    (hb:b∈Icc (0:ℝ) 1)(h:twoBoxRatio b≤twoBoxS y):b≤twoBoxRoot y:=by
  by_contra! hlt
  have hh:=twoBoxRatio_strictMono (twoBoxRoot_mem (twoBoxS_nonneg hy.1) (twoBoxS_small hy)) hb hlt
  rw [twoBoxRatio_root (twoBoxS_nonneg hy.1) (twoBoxS_small hy)] at hh
  exact (not_lt_of_ge h) hh

theorem twoBoxRoot_eq_multiplier (y:ℝ):twoBoxRoot y=y*twoBoxMultiplier y:=by
  unfold twoBoxRoot twoBoxMultiplier
  rw [←mul_div_assoc]
  congr 1
  unfold twoBoxS
  ring

theorem twoBoxMultiplier_pos {y:ℝ}(hy:0≤y):0<twoBoxMultiplier y:=by
  unfold twoBoxMultiplier
  positivity

theorem twoBoxMultiplier_strictMono : StrictMonoOn twoBoxMultiplier (Icc (0:ℝ) (1/10)):=by
  intro a ha b hb hab
  have hs:twoBoxS a≤twoBoxS b:=(twoBoxS_strictMono ha.1 hb.1 hab).le
  have ht:Real.sqrt (1-twoBoxS b^2)≤Real.sqrt (1-twoBoxS a^2):=
    Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (twoBoxS_nonneg ha.1) hs 2) 1)
  have hnum:4+6*a+4*a^2+a^3<4+6*b+4*b^2+b^3:=by
    have h2:=pow_le_pow_left₀ ha.1 hab.le 2
    have h3:=pow_le_pow_left₀ ha.1 hab.le 3
    linarith
  have hb0:0≤b:=hb.1
  unfold twoBoxMultiplier
  exact (div_lt_div_of_pos_right hnum (by positivity)).trans_le
    (div_le_div_of_nonneg_left (by positivity : 0≤4+6*b+4*b^2+b^3) (by positivity) (add_le_add_right ht 1))

theorem twoBoxRoot_strictMono :StrictMonoOn twoBoxRoot (Icc (0:ℝ) (1/10)):=by
  intro a ha b hb hab
  rw [twoBoxRoot_eq_multiplier,twoBoxRoot_eq_multiplier]
  exact (mul_lt_mul_of_pos_right hab (twoBoxMultiplier_pos ha.1)).trans_le
    (mul_le_mul_of_nonneg_left (twoBoxMultiplier_strictMono ha hb hab).le hb.1)

private theorem twoBoxRoot_domain_1 {y:ℝ}(hy:y∈Icc (0:ℝ) (12/1000)):
    twoBoxRoot y∈Icc (0:ℝ) (24450075/1000000000):=by
  have ha:y∈Icc (0:ℝ) (1/10):=⟨hy.1,hy.2.trans (by norm_num)⟩
  have htop:twoBoxRoot (12/1000)≤24450075/1000000000:=
    twoBoxRoot_le_of_ratio (by norm_num) (by norm_num) (by norm_num [twoBoxS,twoBoxRatio])
  exact ⟨(twoBoxRoot_mem (twoBoxS_nonneg hy.1) (twoBoxS_small ha)).1,
    (twoBoxRoot_strictMono.monotoneOn ha (by norm_num : (12/1000:ℝ)∈Icc 0 (1/10)) hy.2).trans htop⟩

private theorem twoBoxRoot_domain_2 {y:ℝ}(hy:y∈Icc (0:ℝ) (12/1000)):
    twoBoxRoot (twoBoxRoot y)∈Icc (0:ℝ) (50854160/1000000000):=by
  have h:=twoBoxRoot_domain_1 hy
  have h1:twoBoxRoot y∈Icc (0:ℝ) (1/10):=⟨h.1,h.2.trans (by norm_num)⟩
  have ht:twoBoxRoot (24450075/1000000000)≤50854160/1000000000:=
    twoBoxRoot_le_of_ratio (by norm_num) (by norm_num) (by norm_num [twoBoxS,twoBoxRatio])
  exact ⟨(twoBoxRoot_mem (twoBoxS_nonneg h.1) (twoBoxS_small h1)).1,
    (twoBoxRoot_strictMono.monotoneOn h1 (by norm_num : (24450075/1000000000:ℝ)∈Icc 0 (1/10)) h.2).trans ht⟩

theorem twoBoxRoot_three_domain {y:ℝ}(hy:y∈Icc (0:ℝ) (12/1000)):
    y∈Icc (0:ℝ) (1/10) ∧ twoBoxRoot y∈Icc (0:ℝ) (1/10) ∧
      twoBoxRoot (twoBoxRoot y)∈Icc (0:ℝ) (1/10):=by
  have h1:=twoBoxRoot_domain_1 hy
  have h2:=twoBoxRoot_domain_2 hy
  exact ⟨⟨hy.1,hy.2.trans (by norm_num)⟩,⟨h1.1,h1.2.trans (by norm_num)⟩,⟨h2.1,h2.2.trans (by norm_num)⟩⟩

theorem twoBoxFactor_pos {y:ℝ}(hy:y∈Icc (0:ℝ) (12/1000)):0<twoBoxFactor y:=by
  obtain ⟨h0,h1,h2⟩:=twoBoxRoot_three_domain hy
  exact sq_pos_of_pos (mul_pos (mul_pos (twoBoxMultiplier_pos h0.1) (twoBoxMultiplier_pos h1.1))
    (twoBoxMultiplier_pos h2.1))

theorem twoBoxFactor_strictMono :StrictMonoOn twoBoxFactor (Icc (0:ℝ) (12/1000)):=by
  intro a ha b hb hab
  obtain ⟨a0,a1,a2⟩:=twoBoxRoot_three_domain ha
  obtain ⟨b0,b1,b2⟩:=twoBoxRoot_three_domain hb
  have h1:=twoBoxRoot_strictMono a0 b0 hab
  have h2:=twoBoxRoot_strictMono a1 b1 h1
  have p0:=twoBoxMultiplier_strictMono a0 b0 hab
  have p1:=twoBoxMultiplier_strictMono a1 b1 h1
  have p2:=twoBoxMultiplier_strictMono a2 b2 h2
  unfold twoBoxFactor
  have haP:0≤twoBoxMultiplier a*twoBoxMultiplier (twoBoxRoot a)*
      twoBoxMultiplier (twoBoxRoot (twoBoxRoot a)):=
    (mul_pos (mul_pos (twoBoxMultiplier_pos a0.1) (twoBoxMultiplier_pos a1.1)) (twoBoxMultiplier_pos a2.1)).le
  refine pow_lt_pow_left₀ ?_ haP (by decide)
  have H:(twoBoxMultiplier a*twoBoxMultiplier (twoBoxRoot a))<
      twoBoxMultiplier b*twoBoxMultiplier (twoBoxRoot b):=
    (mul_lt_mul_of_pos_right p0 (twoBoxMultiplier_pos a1.1)).trans_le
      (mul_le_mul_of_nonneg_left p1.le (twoBoxMultiplier_pos b0.1).le)
  exact (mul_lt_mul_of_pos_right H (twoBoxMultiplier_pos a2.1)).trans_le
    (mul_le_mul_of_nonneg_left p2.le (mul_pos (twoBoxMultiplier_pos b0.1) (twoBoxMultiplier_pos b1.1)).le)

theorem twoBoxG_eq_factor (y:ℝ):twoBoxG y=y^2*twoBoxFactor y:=by
  unfold twoBoxG twoBoxFactor
  have h0:=twoBoxRoot_eq_multiplier y
  have h1:=twoBoxRoot_eq_multiplier (twoBoxRoot y)
  have h2:=twoBoxRoot_eq_multiplier (twoBoxRoot (twoBoxRoot y))
  rw [h2,h1,h0]
  ring

theorem twoBoxG_continuous:Continuous twoBoxG:=by
  have H:Continuous twoBoxRoot:=by
    unfold twoBoxRoot twoBoxS
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro y; positivity
  exact (H.comp (H.comp H)).pow 2

theorem twoBoxG_lower_endpoint:twoBoxG (1175/100000)<(1175/100000:ℝ):=by
  let a:ℝ:=11750000/1000000000
  let b:ℝ:=23931140/1000000000
  let c:ℝ:=49730642/1000000000
  let d:ℝ:=108388300/1000000000
  have A:twoBoxRoot a≤b:=twoBoxRoot_le_of_ratio (by norm_num [a]) (by norm_num [b]) (by norm_num [a,b,twoBoxS,twoBoxRatio])
  have B:twoBoxRoot b≤c:=twoBoxRoot_le_of_ratio (by norm_num [b]) (by norm_num [c]) (by norm_num [b,c,twoBoxS,twoBoxRatio])
  have C:twoBoxRoot c≤d:=twoBoxRoot_le_of_ratio (by norm_num [c]) (by norm_num [d]) (by norm_num [c,d,twoBoxS,twoBoxRatio])
  obtain ⟨h0,h1,h2⟩:=twoBoxRoot_three_domain (y:=a) (by norm_num [a])
  have AB:twoBoxRoot (twoBoxRoot a)≤c:=(twoBoxRoot_strictMono.monotoneOn h1 (by norm_num [b]) A).trans B
  have ABC:twoBoxRoot (twoBoxRoot (twoBoxRoot a))≤d:=(twoBoxRoot_strictMono.monotoneOn h2 (by norm_num [c]) AB).trans C
  have hnon:0≤twoBoxRoot (twoBoxRoot (twoBoxRoot a)):=(twoBoxRoot_mem (twoBoxS_nonneg h2.1) (twoBoxS_small h2)).1
  have H:twoBoxG a≤d^2:=pow_le_pow_left₀ hnon ABC 2
  have ha:a=(1175/100000:ℝ):=by norm_num [a]
  rw [←ha]
  exact H.trans_lt (by norm_num [a,d])

theorem twoBoxG_upper_endpoint:(12/1000:ℝ)<twoBoxG (12/1000):=by
  let a:ℝ:=12000000/1000000000
  let b:ℝ:=24450073/1000000000
  let c:ℝ:=50854150/1000000000
  let d:ℝ:=111087250/1000000000
  have A:b≤twoBoxRoot a:=le_twoBoxRoot_of_ratio (by norm_num [a]) (by norm_num [b]) (by norm_num [a,b,twoBoxS,twoBoxRatio])
  have B:c≤twoBoxRoot b:=le_twoBoxRoot_of_ratio (by norm_num [b]) (by norm_num [c]) (by norm_num [b,c,twoBoxS,twoBoxRatio])
  have C:d≤twoBoxRoot c:=le_twoBoxRoot_of_ratio (by norm_num [c]) (by norm_num [d]) (by norm_num [c,d,twoBoxS,twoBoxRatio])
  obtain ⟨h0,h1,h2⟩:=twoBoxRoot_three_domain (y:=a) (by norm_num [a])
  have AB:c≤twoBoxRoot (twoBoxRoot a):=B.trans (twoBoxRoot_strictMono.monotoneOn (by norm_num [b]) h1 A)
  have ABC:d≤twoBoxRoot (twoBoxRoot (twoBoxRoot a)):=C.trans (twoBoxRoot_strictMono.monotoneOn (by norm_num [c]) h2 AB)
  have H:d^2≤twoBoxG a:=pow_le_pow_left₀ (by norm_num [d]) ABC 2
  have ha:a=(12/1000:ℝ):=by norm_num [a]
  rw [←ha]
  exact (by norm_num [a,d]:a<d^2).trans_le H

theorem exists_twoBoxBarrier : ∃ y∈Ioo (1175/100000:ℝ) (12/1000),twoBoxG y=y:=by
  let f:=fun y:ℝ=>twoBoxG y-y
  have hf:Continuous f:=twoBoxG_continuous.sub continuous_id
  have hL:f (1175/100000)<0:=sub_neg.mpr twoBoxG_lower_endpoint
  have hU:0<f (12/1000):=sub_pos.mpr twoBoxG_upper_endpoint
  obtain ⟨y,hy,hz⟩:=intermediate_value_Icc (by norm_num : (1175/100000:ℝ)≤12/1000) hf.continuousOn
    (show (0:ℝ)∈Icc (f (1175/100000)) (f (12/1000)) from ⟨hL.le,hU.le⟩)
  have hy0:(1175/100000:ℝ)<y:=lt_of_le_of_ne hy.1 (fun h=>by rw [←h] at hz; linarith)
  have hy1:y<(12/1000:ℝ):=lt_of_le_of_ne hy.2 (fun h=>by rw [h] at hz; linarith)
  exact ⟨y,⟨hy0,hy1⟩,sub_eq_zero.mp hz⟩

theorem twoBoxBarrier_unique {a b:ℝ}(ha:a∈Icc (0:ℝ) (12/1000))(ha0:0<a)
    (hb:b∈Icc (0:ℝ) (12/1000))(hb0:0<b)(hA:twoBoxG a=a)(hB:twoBoxG b=b):a=b:=by
  have F(z:ℝ)(hz:0<z)(h:twoBoxG z=z):z*twoBoxFactor z=1:=by
    rw [twoBoxG_eq_factor] at h
    have H:z*(z*twoBoxFactor z)=z*1:=by nlinarith only [h]
    exact mul_left_cancel₀ hz.ne' H
  have H {x y:ℝ}(hx:x∈Icc (0:ℝ) (12/1000))(hy:y∈Icc (0:ℝ) (12/1000))
      (hx0:0<x)(hy0:0<y)(heX:twoBoxG x=x)(heY:twoBoxG y=y)(hxy:x<y):False:=by
    have hg:=twoBoxFactor_strictMono hx hy hxy
    have hI: x*twoBoxFactor x<y*twoBoxFactor y:=
      (mul_lt_mul_of_pos_right hxy (twoBoxFactor_pos hx)).trans_le
        (mul_le_mul_of_nonneg_left hg.le hy0.le)
    rw [F x hx0 heX,F y hy0 heY] at hI
    exact (lt_irrefl _) hI
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (H ha hb ha0 hb0 hA hB h)
  · exact h
  · exact False.elim (H hb ha hb0 ha0 hB hA h)

theorem twoBoxG_quadratic {s y:ℝ}(hs:s∈Ioo (1175/100000:ℝ) (12/1000))
    (hfix:twoBoxG s=s)(hy:0≤y)(hys:y≤s):twoBoxG y≤s*(y/s)^2:=by
  have hs0:0<s:=by linarith [hs.1]
  have hsI:s∈Icc (0:ℝ) (12/1000):=⟨hs0.le,hs.2.le⟩
  have hyI:y∈Icc (0:ℝ) (12/1000):=⟨hy,hys.trans hsI.2⟩
  have hKs:twoBoxFactor s=s⁻¹:=by
    rw [twoBoxG_eq_factor] at hfix
    have H:s*(s*twoBoxFactor s)=s*1:=by nlinarith only [hfix]
    have H':s*twoBoxFactor s=1:=mul_left_cancel₀ hs0.ne' H
    rw [←one_div]
    apply (eq_div_iff hs0.ne').2
    linarith [mul_comm s (twoBoxFactor s)]
  rw [twoBoxG_eq_factor]
  calc
    _≤y^2*twoBoxFactor s:=mul_le_mul_of_nonneg_left (twoBoxFactor_strictMono.monotoneOn hyI hsI hys) (sq_nonneg _)
    _=_:=by rw [hKs];field_simp

theorem twoBox_seed_exp_upper :Real.exp (23/1000:ℝ)<twoBoxPhi (11635/1000000):=by
  have H:=Real.exp_bound' (x:=23/1000) (by norm_num) (by norm_num) (n:=5) (by decide)
  exact H.trans_lt (by norm_num [twoBoxPhi,Finset.sum_range_succ])

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end
