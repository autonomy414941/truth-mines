module

public import TruthMines.Results.MetricVoting.ThreeTypes.Mix
public import TruthMines.Results.MetricVoting.ThreeTypes.Triple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two parts of the tail

Use scaled positions in [0,a], [0,b], [0,c]. On the second ballot the
third leader is inserted at fraction k, with scaled gap g. The first
part uses the final interval [r,c] on the third axis. The other part
uses overlapping intervals to make the combined marginal uniform.
-/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Mix

/-- Conditions for the coupling. The bounds on each length are relative
to the sum after subtracting the left endpoints. -/
structure Layout (a b c k g D r : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  c0 : 0 < c
  total : a+b+c = 1
  k0 : 0 < k
  k1 : k < 1
  r0 : 0 ≤ r
  r1 : r ≤ (1-k)*c
  goal : 2*D = 1 + 2*g*(1-k)
  first : a*k+b*k+(c-r) = 2*(D-a*(1-k)-r)
  f₁ : a*k ≤ D-a*(1-k)-r
  f₂ : b*k ≤ D-a*(1-k)-r
  f₃ : c-r ≤ D-a*(1-k)-r
  s₁ : a*(1-k) ≤ D-b*k-g
  s₂ : b*(1-k) ≤ D-b*k-g
  s₃ : c ≤ D-b*k-g

structure Site (a b c k g D : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  early : Prop
  X : 0 ≤ x ∧ x ≤ a
  Y : 0 ≤ y ∧ y ≤ b
  Z : 0 ≤ z ∧ z ≤ c
  left : early → y ≤ b*k
  right : ¬early → b*k ≤ y
  plane : x+y+z+g*mark (¬early) = D

namespace Layout

variable {a b c k g D r p t u : ℝ} {f h l : ℝ → ℝ} (s : Layout a b c k g D r)

include s

theorem mix_weight :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ (1-k)*(1-p)*(c-r) = k*r := by
  have hn := s.r0
  have hk := s.k0
  have he := s.r1
  have kp := sub_pos.mpr s.k1
  have hc : 0 < c-r := by linarith only [he,mul_pos hk s.c0]
  have pos := mul_pos kp hc
  refine ⟨1 - k*r / ((1-k)*(c-r)),sub_nonneg.mpr ((div_le_one pos).mpr ?_),
    sub_le_self _ (div_nonneg (mul_nonneg hk.le hn) pos.le),?_⟩
  · linarith only [he]
  linarith only [div_mul_cancel₀ (k*r) pos.ne']

theorem second_balance (eq : (1-k)*(1-p)*(c-r) = k*r) :
    a*(1-k)+b*(1-k)+blend p c r = 2*(D-b*k-g) := by
  apply mul_left_cancel₀ (sub_pos.mpr s.k1).ne'
  unfold blend
  linarith only [eq,congrArg (fun x : ℝ => k*x) s.first,s.goal,s.total]

theorem first_mean (hf : Continuous f) (hh : Continuous h) (hl : Continuous l)
    (test : ∀ j : Site a b c k g D, f j.x + h j.y + l j.z + u*mark j.early ≤ t) :
    mean f (a*(1-k)) a + mean h 0 (b*k) + mean l r c ≤ t-u := by
  let F : Axis := ⟨a*k,fun x => f (a*(1-k)+x),hf.comp (continuous_const.add continuous_id')⟩
  let G : Axis := ⟨b*k,h,hh⟩
  let H : Axis := ⟨c-r,fun z => l (r+z),hl.comp (continuous_const.add continuous_id')⟩
  have bound : Bound F G H (D-a*(1-k)-r) (t-u) := by
    rintro x y z ⟨⟨hx,ex⟩,⟨hy,ey⟩,⟨hz,ez⟩,eq⟩
    change x ≤ a*k at ex
    change y ≤ b*k at ey
    change z ≤ c-r at ez
    have low := mul_nonneg s.a0.le (sub_nonneg.mpr s.k1.le)
    have high := mul_le_of_le_one_right s.b0.le s.k1.le
    let j : Site a b c k g D := ⟨a*(1-k)+x,y,r+z,True,
      ⟨add_nonneg low hx,by linarith only [ex]⟩,⟨hy,ey.trans high⟩,
      ⟨add_nonneg s.r0 hz,by linarith only [ez]⟩,fun _ => ey,fun h => False.elim (h trivial),
      by simp [mark]; linarith only [eq]⟩
    simpa [j,F,G,H,mark,le_sub_iff_add_le] using test j
  have he := bound.plain le_rfl le_rfl le_rfl s.first s.f₁ s.f₂ s.f₃
  change mean (fun x => f (a*(1-k)+x)) 0 (a*k) + mean h 0 (b*k) +
    mean (fun z => l (r+z)) 0 (c-r) ≤ t-u at he
  rwa [mean_shift,mean_shift,show a*(1-k)+a*k=a by ring,add_sub_cancel] at he

theorem second_mean (hf : Continuous f) (hh : Continuous h) (hl : Continuous l)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (eq : (1-k)*(1-p)*(c-r) = k*r)
    (test : ∀ j : Site a b c k g D, f j.x + h j.y + l j.z + u*mark j.early ≤ t) :
    mean f 0 (a*(1-k)) + mean h (b*k) b + blend p (mean l 0 c) (mean l 0 r) ≤ t := by
  let F : Axis := ⟨a*(1-k),f,hf⟩
  let G : Axis := ⟨b*(1-k),fun y => h (b*k+y),hh.comp (continuous_const.add continuous_id')⟩
  let H : Axis := ⟨c,l,hl⟩
  have bound : Bound F G H (D-b*k-g) t := by
    rintro x y z ⟨⟨hx,ex⟩,⟨hy,ey⟩,⟨hz,ez⟩,e⟩
    change x ≤ a*(1-k) at ex
    change y ≤ b*(1-k) at ey
    let j : Site a b c k g D := ⟨x,b*k+y,z,False,
      ⟨hx,ex.trans (mul_le_of_le_one_right s.a0.le (sub_le_self _ s.k0.le))⟩,
      ⟨add_nonneg (mul_nonneg s.b0.le s.k0.le) hy,by linarith only [ey]⟩,
      ⟨hz,ez⟩,False.elim,fun _ => le_add_of_nonneg_right hy,by simp [mark]; linarith only [e]⟩
    simpa [j,F,G,H,mark] using test j
  have fit : Fits F G H (D-b*k-g) (a*(1-k)) (b*(1-k)) c r p :=
    ⟨⟨mul_nonneg s.a0.le (sub_nonneg.mpr s.k1.le),le_rfl,s.s₁⟩,
      ⟨mul_nonneg s.b0.le (sub_nonneg.mpr s.k1.le),le_rfl,s.s₂⟩,⟨s.c0.le,le_rfl,s.s₃⟩,
      s.r0,s.r1.trans (mul_le_of_le_one_left s.c0.le (sub_le_self _ s.k0.le)),hp,hp',
      s.second_balance eq⟩
  have he := bound.mixed fit
  change mean f 0 (a*(1-k)) + mean (fun y => h (b*k+y)) 0 (b*(1-k)) +
    blend p (mean l 0 c) (mean l 0 r) ≤ t at he
  rwa [mean_shift,show b*k+b*(1-k)=b by ring] at he

theorem law (hf : Continuous f) (hh : Continuous h) (hl : Continuous l)
    (test : ∀ j : Site a b c k g D, f j.x + h j.y + l j.z + u*mark j.early ≤ t) :
    mean f 0 a + mean h 0 b + mean l 0 c + u*k ≤ t := by
  obtain ⟨p,hp,hp',eq⟩ := s.mix_weight
  have E := s.first_mean hf hh hl test
  have L := s.second_mean hf hh hl hp hp' eq test
  have mx : k*mean f (a*(1-k)) a + (1-k)*mean f 0 (a*(1-k)) = mean f 0 a := by
    apply mul_left_cancel₀ s.a0.ne'
    linarith only [mean_split hf 0 (a*(1-k)) a]
  have my : k*mean h 0 (b*k) + (1-k)*mean h (b*k) b = mean h 0 b := by
    apply mul_left_cancel₀ s.b0.ne'
    linarith only [mean_split hh 0 (b*k) b]
  have mz : k*mean l r c + (1-k)*blend p (mean l 0 c) (mean l 0 r) = mean l 0 c := by
    have le : 0 < c-r := by linarith only [s.r1,mul_pos s.k0 s.c0]
    apply mul_left_cancel₀ le.ne'
    unfold blend
    linarith only [congrArg (fun y : ℝ => y*k) (mean_split hl 0 r c),
      congrArg (fun y : ℝ => y*mean l 0 c) eq,congrArg (fun y : ℝ => y*mean l 0 r) eq]
  linarith only [mx,my,mz,mul_le_mul_of_nonneg_left E s.k0.le,
    mul_le_mul_of_nonneg_left L (sub_nonneg.mpr s.k1.le)]

end Layout

end TruthMines.MetricVoting.ThreeTypes
