import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset Filter Topology Matrix

namespace TruthMines.FewDistances.LargeRatio
namespace SWNearCubeNorm
abbrev Point3 := ℝ × ℝ × ℝ

theorem convex_image_of_segment {C : Set Point3} (hC : Convex ℝ C) (F : ℝ → Point3)
    (ha : F (-1)∈C) (hb : F 1∈C)
    (hF : ∀ (a b : ℝ), a+b=1 → a • F (-1)+b • F 1=F (b-a))
    {x : ℝ} (hx : -1≤x ∧ x≤1) : F x∈C := by
  let a := (1-x)/2
  let b := (1+x)/2
  have h₁ : 0≤a := by dsimp [a]; linarith [hx.2]
  have h₂ : 0≤b := by dsimp [b]; linarith [hx.1]
  have h₃ : a+b=1 := by dsimp [a,b]; ring
  have h₄ : b-a=x := by dsimp [a,b]; ring
  have H := hC ha hb h₁ h₂ h₃
  rwa [hF a b h₃,h₄] at H

theorem axial_prisms_contain_half_cube
    (C : Set Point3) (hC : Convex ℝ C)
    (hax : ∀ x z : ℝ, (x=-1 ∨ x=1) → (z=-1 ∨ z=1) → (x,0,z)∈C)
    (hay : ∀ y z : ℝ, (y=-1 ∨ y=1) → (z=-1 ∨ z=1) → (0,y,z)∈C)
    {x y z : ℝ} (hx : |x|≤1/2) (hy : |y|≤1/2) (hz : |z|≤1/2) :
    (x,y,z)∈C := by
  have hz' := abs_le.mp hz
  have hbz : -1≤z ∧ z≤1 := ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
  have ax (u : ℝ) (hu : u=-1 ∨ u=1) : (u,0,z)∈C := by
    apply convex_image_of_segment hC (fun t => (u,0,t)) (hax u _ hu (Or.inl rfl))
      (hax u _ hu (Or.inr rfl)) _ hbz
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*u) hab]
  have ay (u : ℝ) (hu : u=-1 ∨ u=1) : (0,u,z)∈C := by
    apply convex_image_of_segment hC (fun t => (0,u,t)) (hay u _ hu (Or.inl rfl))
      (hay u _ hu (Or.inr rfl)) _ hbz
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*u) hab]
  have hhx := abs_le.mp hx
  have hhy := abs_le.mp hy
  have X : (2*x,0,z)∈C := by
    apply convex_image_of_segment hC (fun t => (t,0,z)) (ax _ (Or.inl rfl))
      (ax _ (Or.inr rfl)) _ ⟨by linarith [hhx.1],by linarith [hhx.2]⟩
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*z) hab]
  have Y : (0,2*y,z)∈C := by
    apply convex_image_of_segment hC (fun t => (0,t,z)) (ay _ (Or.inl rfl))
      (ay _ (Or.inr rfl)) _ ⟨by linarith [hhy.1],by linarith [hhy.2]⟩
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*z) hab]
  have M := hC X Y (show (0:ℝ)≤1/2 by norm_num)
    (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  convert M using 1
  ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;> ring

theorem convex_contains_prism {C : Set Point3} (hC : Convex ℝ C)
    (hx : ∀ (s t : ℝ), (s = -1 ∨ s = 1) → (t = -1 ∨ t = 1) → (s,0,t) ∈ C)
    (hy : ∀ (s t : ℝ), (s = -1 ∨ s = 1) → (t = -1 ∨ t = 1) → (0,s,t) ∈ C)
    {x y z : ℝ} (hd : |x| + |y| ≤ 1) (hz : |z| ≤ 1) : (x,y,z) ∈ C := by
  have X (s : ℝ) (hs : s = -1 ∨ s = 1) : (s,0,z) ∈ C := by
    apply convex_image_of_segment hC (fun t => (s,0,t)) (hx s _ hs (.inl rfl))
      (hx s _ hs (.inr rfl)) _ (abs_le.mp hz)
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*s) hab]
  have Y (s : ℝ) (hs : s = -1 ∨ s = 1) : (0,s,z) ∈ C := by
    apply convex_image_of_segment hC (fun t => (0,s,t)) (hy s _ hs (.inl rfl))
      (hy s _ hs (.inr rfl)) _ (abs_le.mp hz)
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*s) hab]
  let F (u v : ℝ) : Point3 := ((u+v)/2,(u-v)/2,z)
  have H (u : ℝ) (hu : u = -1 ∨ u = 1) (v : ℝ) (hv : -1 ≤ v ∧ v ≤ 1) : F u v ∈ C := by
    apply convex_image_of_segment hC (F u) _ _ _ hv
    · rcases hu with h|h <;> subst u
      · convert X (-1) (.inl rfl) using 1 <;> norm_num [F]
      · convert Y 1 (.inr rfl) using 1 <;> norm_num [F]
    · rcases hu with h|h <;> subst u
      · convert Y (-1) (.inl rfl) using 1 <;> norm_num [F]
      · convert X 1 (.inr rfl) using 1 <;> norm_num [F]
    · intro a b hab
      ext <;> simp [F,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
        nlinarith [congrArg (fun t : ℝ => t*u) hab, congrArg (fun t : ℝ => t*z) hab]
  have hu := abs_le.mp (le_trans (abs_add_le x y) hd)
  have hv := abs_le.mp (le_trans (abs_sub x y) hd)
  have h := convex_image_of_segment hC (fun t => F t (x-y))
    (H _ (.inl rfl) _ hv) (H _ (.inr rfl) _ hv) (by
      intro a b hab
      ext <;> simp [F,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
        nlinarith [congrArg (fun t : ℝ => t*(x-y)) hab, congrArg (fun t : ℝ => t*z) hab]) hu
  convert h using 1
  ext <;> simp [F] <;> ring

theorem norm_one_prism_collar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (hP : ∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → ‖T (x,y,z)‖≤1)
    {x y z : ℝ} (hd : |x|+|y|<1) (hz : |z|≤1) (hn : ‖T (x,y,z)‖=1) : |z|=1 := by
  by_contra h
  have hz' := lt_of_le_of_ne hz h
  let m := max (|x|+|y|) |z|
  have hm : m < 1 := max_lt hd hz'
  have hm₀ : 0 ≤ m := le_trans (abs_nonneg _) (le_max_right _ _)
  let a := (m+1)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  have hma : m ≤ a := by dsimp [a]; linarith
  have h := hP (x/a) (y/a) (z/a) (by
    rw [abs_div x a,abs_div y a,abs_of_pos ha,←add_div,div_le_iff₀ ha,one_mul]
    exact le_trans (le_max_left _ _) hma) (by
    rw [abs_div z a,abs_of_pos ha,div_le_iff₀ ha,one_mul]
    exact le_trans (le_max_right _ _) hma)
  have hh : (x/a,y/a,z/a) = (1/a) • ((x,y,z) : Point3) := by
    ext <;> simp [Prod.smul_mk,smul_eq_mul] <;> ring
  rw [hh, map_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  have i := (div_le_iff₀ ha).mp h
  linarith
/-- Two points close to opposite corners of a coordinate edge, and inside the
global unit box, have transverse difference at most the short radius. -/
theorem transverse_near_boundary {p q r t : ℝ}
    (ht : t = 0 ∨ t = 1) (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hpt : |p-t| ≤ r) (hqt : |q-t| ≤ r) : |p-q| ≤ r := by
  have hp' := abs_le.mp hpt
  have hq' := abs_le.mp hqt
  rcases ht with h|h <;> subst t <;> apply abs_le.mpr <;> constructor <;>
    linarith [hp.1,hp.2,hq.1,hq.2,hp'.1,hp'.2,hq'.1,hq'.2]

private theorem endpoints_of_difference {a b r : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hpa : |a-0| ≤ r) (hqb : |b-1| ≤ r) (hr : r < 1/2)
    (h : |b-a| = 1) : a = 0 ∧ b = 1 := by
  have H := (abs_le.mp hpa).2
  have K := (abs_le.mp hqb).1
  have hp : 0 ≤ b-a := by linarith
  rw [abs_of_nonneg hp] at h
  constructor <;> linarith [ha.1,hb.2]

/-- The norm-one collar condition suffices to pin the two axial coordinates.
The analytic input is instantiated by the norm-one prism lemma after reordering axes. -/
theorem lock_parallel_edge {r a b u v p q u₀ p₀ : ℝ}
    (hr : r < 1/2)
    (hu₀ : u₀=0 ∨ u₀=1) (hp₀ : p₀=0 ∨ p₀=1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (ha' : |a-0|≤r) (hb' : |b-1|≤r)
    (hu' : |u-u₀|≤r) (hv' : |v-u₀|≤r) (hp' : |p-p₀|≤r) (hq' : |q-p₀|≤r)
    (collar : |v-u|+|q-p|<1 → |b-a|≤1 → |b-a|=1) :
    a = 0 ∧ b = 1 := by
  apply endpoints_of_difference ha hb ha' hb' hr
  apply collar
  · linarith [transverse_near_boundary hu₀ hv hu hv' hu',
      transverse_near_boundary hp₀ hq hp hq' hp']
  · exact abs_le.mpr ⟨by linarith [hb.1,ha.2],by linarith [ha.1,hb.2]⟩

theorem unit_prism_locks_edge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (hP : ∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → ‖T (x,y,z)‖≤1)
    {r a b u v p q u₀ p₀ : ℝ} (hr : r < 1/2)
    (hu₀ : u₀=0 ∨ u₀=1) (hp₀ : p₀=0 ∨ p₀=1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (ha' : |a-0|≤r) (hb' : |b-1|≤r)
    (hu' : |u-u₀|≤r) (hv' : |v-u₀|≤r) (hp' : |p-p₀|≤r) (hq' : |q-p₀|≤r)
    (hn : ‖T (v-u,q-p,b-a)‖ = 1) : a = 0 ∧ b = 1 :=
  lock_parallel_edge hr hu₀ hp₀ ha hb hu hv hp hq ha' hb' hu' hv' hp' hq'
    (fun hd hz => norm_one_prism_collar T hP hd hz hn)

def sevenCorners (lam : ℝ) : Set Point3 :=
  {p | p=(0,0,lam) ∨ p=(1,0,0) ∨ p=(1,0,1) ∨ p=(0,1,0) ∨
    p=(0,1,1) ∨ p=(1,1,0) ∨ p=(1,1,1)}
theorem seven_corners_contain_cuboctahedron_vertices
    {C : Set Point3} (hC : Convex ℝ C) {lam : ℝ} (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, p-q ∈ C) :
    (0,-1,-1) ∈ C ∧
    (0,-1,1) ∈ C ∧
    (0,1,-1) ∈ C ∧
    (0,1,1) ∈ C ∧
    (-1,0,-1) ∈ C ∧
    (-1,0,1) ∈ C ∧
    (1,0,-1) ∈ C ∧
    (1,0,1) ∈ C ∧
    (-1,-1,0) ∈ C ∧
    (-1,1,0) ∈ C ∧
    (1,-1,0) ∈ C ∧
    (1,1,0) ∈ C := by
  have h0 : (0,-1,-1) ∈ C := by
    convert hD (1,0,0) (by simp [sevenCorners]) (1,1,1) (by simp [sevenCorners]) using 1 <;> norm_num
  have h1 : (0,-1,1) ∈ C := by
    convert hD (1,0,1) (by simp [sevenCorners]) (1,1,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h2 : (0,1,-1) ∈ C := by
    convert hD (1,1,0) (by simp [sevenCorners]) (1,0,1) (by simp [sevenCorners]) using 1 <;> norm_num
  have h3 : (0,1,1) ∈ C := by
    convert hD (1,1,1) (by simp [sevenCorners]) (1,0,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h4 : (-1,0,-1) ∈ C := by
    convert hD (0,1,0) (by simp [sevenCorners]) (1,1,1) (by simp [sevenCorners]) using 1 <;> norm_num
  have h5 : (-1,0,1) ∈ C := by
    convert hD (0,1,1) (by simp [sevenCorners]) (1,1,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h6 : (1,0,-1) ∈ C := by
    convert hD (1,1,0) (by simp [sevenCorners]) (0,1,1) (by simp [sevenCorners]) using 1 <;> norm_num
  have h7 : (1,0,1) ∈ C := by
    convert hD (1,1,1) (by simp [sevenCorners]) (0,1,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h8 : (-1,-1,0) ∈ C := by
    have H := hC (hD (0,0,lam) (by simp [sevenCorners]) (1,1,0) (by simp [sevenCorners]))
      (hD (0,0,lam) (by simp [sevenCorners]) (1,1,1) (by simp [sevenCorners]))
      (sub_nonneg.mpr hlam.2) hlam.1 (show 1-lam+lam=1 by ring)
    convert H using 1
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,Prod.mk_sub_mk,smul_eq_mul] <;> ring
  have h9 : (-1,1,0) ∈ C := by
    convert hD (0,1,0) (by simp [sevenCorners]) (1,0,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h10 : (1,-1,0) ∈ C := by
    convert hD (1,0,0) (by simp [sevenCorners]) (0,1,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h11 : (1,1,0) ∈ C := by
    have H := hC (hD (1,1,0) (by simp [sevenCorners]) (0,0,lam) (by simp [sevenCorners]))
      (hD (1,1,1) (by simp [sevenCorners]) (0,0,lam) (by simp [sevenCorners]))
      (sub_nonneg.mpr hlam.2) hlam.1 (show 1-lam+lam=1 by ring)
    convert H using 1
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,Prod.mk_sub_mk,smul_eq_mul] <;> ring
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
theorem seven_corners_contain_three_prisms
    {C : Set Point3} (hC : Convex ℝ C) {lam : ℝ} (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, p-q ∈ C) :
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → (z,x,y) ∈ C) ∧
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → (y,z,x) ∈ C) ∧
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → (x,y,z) ∈ C) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ :=
    seven_corners_contain_cuboctahedron_vertices hC hlam hD
  have p0 (x y z : ℝ) (hxy : |x|+|y|≤1) (hz : |z|≤1) : (z,x,y) ∈ C := by
    let D : Set Point3 := {p | (p.2.2,p.1,p.2.1) ∈ C}
    have hD' : Convex ℝ D := by
      intro p hp q hq a b ha hb hab
      exact hC hp hq ha hb hab
    exact convex_contains_prism (C:=D) hD'
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h8,h10,h9,h11])
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h4,h6,h5,h7]) hxy hz
  have p1 (x y z : ℝ) (hxy : |x|+|y|≤1) (hz : |z|≤1) : (y,z,x) ∈ C := by
    let D : Set Point3 := {p | (p.2.1,p.2.2,p.1) ∈ C}
    have hD' : Convex ℝ D := by
      intro p hp q hq a b ha hb hab
      exact hC hp hq ha hb hab
    exact convex_contains_prism (C:=D) hD'
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h0,h2,h1,h3])
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h8,h9,h10,h11]) hxy hz
  have p2 (x y z : ℝ) (hxy : |x|+|y|≤1) (hz : |z|≤1) : (x,y,z) ∈ C := by
    let D : Set Point3 := {p | (p.1,p.2.1,p.2.2) ∈ C}
    have hD' : Convex ℝ D := by
      intro p hp q hq a b ha hb hab
      exact hC hp hq ha hb hab
    exact convex_contains_prism (C:=D) hD'
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h4,h5,h6,h7])
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h0,h1,h2,h3]) hxy hz
  exact ⟨p0,p1,p2⟩
def rotX : Point3 →ₗ[ℝ] Point3 where
  toFun p := (p.2.2,p.1,p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rotY : Point3 →ₗ[ℝ] Point3 where
  toFun p := (p.2.1,p.2.2,p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem seven_norm_axes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) {lam : ℝ} (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, ‖T (p-q)‖≤1) :
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → ‖(T.comp rotX) (x,y,z)‖≤1) ∧
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → ‖(T.comp rotY) (x,y,z)‖≤1) ∧
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → ‖T (x,y,z)‖≤1) := by
  let C : Set Point3 := {p | ‖T p‖≤1}
  have hC : Convex ℝ C := by
    intro p hp q hq a b ha hb hab
    change ‖T p‖≤1 at hp
    change ‖T q‖≤1 at hq
    change ‖T (a • p + b • q)‖≤1
    rw [map_add, map_smul, map_smul]
    calc
      _ ≤ ‖a • T p‖ + ‖b • T q‖ := norm_add_le _ _
      _ = a*‖T p‖+b*‖T q‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
        (mul_le_mul_of_nonneg_left hq hb)
      _ = 1 := by simpa only [mul_one] using hab
  exact seven_corners_contain_three_prisms (C:=C) hC hlam hD
def corner : Fin 6 → Point3 := ![(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)]
theorem in_unit_interval_of_two_witnesses {a : ℝ}
    (h0 : |a - 0| ≤ 1) (h1 : |a - 1| ≤ 1) : 0 ≤ a ∧ a ≤ 1 := by
  have h0' := (abs_le.mp h0).2
  have h1' := (abs_le.mp h1).1
  constructor <;> linarith

theorem coordinate_box_of_corner_diameter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) (outer : ∀ p : Point3,
      |p.1|≤‖T p‖ ∧ |p.2.1|≤‖T p‖ ∧ |p.2.2|≤‖T p‖)
    (p : Point3) (h : ∀ k : Fin 6, ‖T (p-corner k)‖≤1) :
    (0≤p.1 ∧ p.1≤1) ∧ (0≤p.2.1 ∧ p.2.1≤1) ∧ (0≤p.2.2 ∧ p.2.2≤1) := by
  have A0 := (outer (p-corner 0)).1.trans (h 0)
  have A1 := (outer (p-corner 2)).1.trans (h 2)
  have B0 := (outer (p-corner 2)).2.1.trans (h 2)
  have B1 := (outer (p-corner 0)).2.1.trans (h 0)
  have C0 := (outer (p-corner 0)).2.2.trans (h 0)
  have C1 := (outer (p-corner 1)).2.2.trans (h 1)
  exact ⟨in_unit_interval_of_two_witnesses A0 A1,
    in_unit_interval_of_two_witnesses B0 B1,in_unit_interval_of_two_witnesses C0 C1⟩

/-- A unit axis with both signed neighboring axial sums in the unit ball
has a unique norming functional on the span of the three axes. -/
theorem axial_coordinate_le_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w : E) (U : ‖u‖=1)
    (V₁ : ‖u+v‖≤1) (V₂ : ‖u-v‖≤1) (W₁ : ‖u+w‖≤1) (W₂ : ‖u-w‖≤1)
    (x y z : ℝ) : |x|≤‖x • u+y • v+z • w‖ := by
  obtain ⟨f,fn,fe⟩ := exists_dual_vector'' ℝ u
  rw [U] at fe
  norm_num at fe
  have D (e : E) : |f e|≤‖e‖ := by
    rw [←Real.norm_eq_abs]
    exact (f.le_opNorm e).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right fn (norm_nonneg e))
  have E (e : E) := (le_abs_self _).trans (D e)
  have fv : f v=0 := by
    have h1 := (E (u+v)).trans V₁
    have h2 := (E (u-v)).trans V₂
    rw [map_add,fe] at h1
    rw [map_sub,fe] at h2
    linarith
  have fw : f w=0 := by
    have h1 := (E (u+w)).trans W₁
    have h2 := (E (u-w)).trans W₂
    rw [map_add,fe] at h1
    rw [map_sub,fe] at h2
    linarith
  have H := D (x • u+y • v+z • w)
  simpa [map_add,map_smul,fe,fv,fw,smul_eq_mul] using H


theorem seven_near_cube_axes_and_box
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) {t : ℝ} (ht : 0≤t ∧ t≤1)
    (unit : ∀ p ∈ sevenCorners t,∀ q ∈ sevenCorners t,p≠q → ‖T (p-q)‖=1) :
    ‖T (1,0,0)‖=1 ∧ ‖T (0,1,0)‖=1 ∧ ‖T (0,0,1)‖=1 ∧
    (∀ v : Point3,|v.1|≤‖T v‖ ∧ |v.2.1|≤‖T v‖ ∧ |v.2.2|≤‖T v‖) ∧
    (∀ x y z : ℝ, |x|≤1/2 → |y|≤1/2 → |z|≤1/2 → ‖T (x,y,z)‖≤1) := by
  have D (p) (hp : p∈sevenCorners t) (q) (hq : q∈sevenCorners t) : ‖T (p-q)‖≤1 := by
    by_cases E : p=q
    · simp [E]
    · exact (unit _ hp _ hq E).le
  have U₁ : ‖T (1,0,0)‖=1 := by
    have Q := unit (1,1,0) (by simp [sevenCorners]) (0,1,0) (by simp [sevenCorners])
      (by intro E; have K := congrArg Prod.fst E; norm_num at K)
    rw [show ((1,1,0) : Point3)-(0,1,0)=(1,0,0) by ext <;> norm_num [Prod.sub_def]] at Q
    exact Q
  have U₂ : ‖T (0,1,0)‖=1 := by
    have Q := unit (1,1,0) (by simp [sevenCorners]) (1,0,0) (by simp [sevenCorners])
      (by intro E; have K := congrArg (fun u : Point3=>u.2.1) E; norm_num at K)
    rw [show ((1,1,0) : Point3)-(1,0,0)=(0,1,0) by ext <;> norm_num [Prod.sub_def]] at Q
    exact Q
  have U₃ : ‖T (0,0,1)‖=1 := by
    have Q := unit (1,0,1) (by simp [sevenCorners]) (1,0,0) (by simp [sevenCorners])
      (by intro E; have K := congrArg (fun u : Point3=>u.2.2) E; norm_num at K)
    rw [show ((1,0,1) : Point3)-(1,0,0)=(0,0,1) by ext <;> norm_num [Prod.sub_def]] at Q
    exact Q
  let u := T (1,0,0)
  let v := T (0,1,0)
  let w := T (0,0,1)
  have base (x y z : ℝ) : T (x,y,z)=x • u+y • v+z • w := by
    change T (x,y,z)=x • T _+y • T _+z • T _
    rw [←map_smul,←map_smul,←map_smul,←map_add,←map_add]
    congr 1
    ext <;> simp [Prod.smul_mk,Prod.add_def,smul_eq_mul]
  have ⟨M₁,M₂,M₃⟩ := seven_norm_axes T ht D
  have uvp : ‖u+v‖≤1 := by
    have H := M₁ 1 0 1 (by norm_num) (by norm_num)
    change ‖T (1,1,0)‖≤1 at H
    simpa only [base,one_smul,zero_smul,add_zero] using H
  have uvm : ‖u-v‖≤1 := by
    have H := M₁ (-1) 0 1 (by norm_num) (by norm_num)
    change ‖T (1,-1,0)‖≤1 at H
    simpa only [base,one_smul,zero_smul,add_zero,neg_smul,sub_eq_add_neg] using H
  have uwp : ‖u+w‖≤1 := by
    simpa only [base,one_smul,zero_smul,add_zero] using M₃ 1 0 1 (by norm_num) (by norm_num)
  have uwm : ‖u-w‖≤1 := by
    simpa only [base,one_smul,zero_smul,add_zero,neg_smul,sub_eq_add_neg] using M₃ 1 0 (-1) (by norm_num) (by norm_num)
  have vwp : ‖v+w‖≤1 := by
    simpa only [base,one_smul,zero_smul,zero_add] using M₃ 0 1 1 (by norm_num) (by norm_num)
  have vwm : ‖v-w‖≤1 := by
    simpa only [base,one_smul,zero_smul,zero_add,neg_smul,sub_eq_add_neg] using M₃ 0 1 (-1) (by norm_num) (by norm_num)
  refine ⟨U₁,U₂,U₃,?_,?_⟩
  · rintro ⟨a,b,c⟩
    rw [base]
    have vu : ‖v-u‖≤1 := by rwa [←norm_neg,neg_sub]
    have wu : ‖w-u‖≤1 := by rwa [←norm_neg,neg_sub]
    have wv : ‖w-v‖≤1 := by rwa [←norm_neg,neg_sub]
    exact ⟨axial_coordinate_le_norm u v w U₁ uvp uvm uwp uwm a b c,
      by convert axial_coordinate_le_norm v u w U₂ (by rwa [add_comm]) vu vwp vwm b a c using 2 <;> abel,
      by convert axial_coordinate_le_norm w u v U₃ (by rwa [add_comm]) wu (by rwa [add_comm]) wv c a b using 2 <;> abel⟩
  · intro x y z hx hy hz
    exact M₃ x y z (by linarith) (by linarith)



/-- The six indexed fixed corners are distinct and differ from the seventh
point on the deleted edge. This provenance separates the exceptional class. -/
theorem seven_corner_indexing (t : ℝ) :
    Function.Injective (Fin.cases (0,0,t) corner : Fin 7 → Point3) ∧
    Set.range (Fin.cases (0,0,t) corner : Fin 7 → Point3)=sevenCorners t := by
  let D := (Fin.cases (0,0,t) corner : Fin 7 → Point3)
  have C : Function.Injective corner := by
    intro i j E
    have H1 := congrArg Prod.fst E
    have H2 := congrArg (fun p : Point3=>p.2.1) E
    have H3 := congrArg (fun p : Point3=>p.2.2) E
    fin_cases i <;> fin_cases j <;> first | rfl |
      (norm_num [corner,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] at H1 <;>
       norm_num [corner,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] at H2 <;>
       norm_num [corner,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] at H3)
  have N (i : Fin 6) : (0,0,t)≠corner i := by
    intro E
    have H1 := congrArg Prod.fst E
    have H2 := congrArg (fun p : Point3=>p.2.1) E
    fin_cases i <;> norm_num [corner,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] at H1 <;>
      norm_num [corner,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] at H2
  constructor
  · intro i j H
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact (N j H).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (N i H.symm).elim
      | succ j => exact congrArg Fin.succ (C H)
  · apply Set.ext
    intro p
    change (∃ q : Fin 7,D q=p) ↔ p∈sevenCorners t
    constructor
    · rintro ⟨i,rfl⟩
      induction i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i =>
        change corner i∈sevenCorners t
        fin_cases i <;> simp [corner,sevenCorners,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ]
    · intro H
      simp only [sevenCorners,Set.mem_setOf_eq] at H
      rcases H with H|H|H|H|H|H|H <;> subst p
      · exact ⟨0,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩

end SWNearCubeNorm
end TruthMines.FewDistances.LargeRatio
