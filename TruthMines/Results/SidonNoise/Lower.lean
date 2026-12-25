module

public import TruthMines.Results.SidonNoise.Middle
public import TruthMines.Results.SidonNoise.ShortProfiles

/-!
# The remaining intervals down to the binary alphabet
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open Profiles

private theorem link19 : Tail (unit 130841 * 2) :=
  bridge f12 f10 2 3 27.2934 (by norm_num [unit, Fits, Below]) middle_range

private theorem link18 : Tail (unit 241374 * (1:ℕ)) :=
  bridge f15 f12 1 2 25.2779 (by norm_num [unit, Fits, Below]) link19

private theorem link17 : Tail (unit 73633 * 3) :=
  bridge f8 f15 3 1 22.4586 (by norm_num [unit, Fits, Below]) link18

private theorem link16 : Tail (unit 204982 * (1:ℕ)) :=
  bridge f14 f8 1 3 21.8493 (by norm_num [unit, Fits, Below]) link17

private theorem link15 : Tail (unit 93007 * 2) :=
  bridge f10 f14 2 1 19.2957 (by norm_num [unit, Fits, Below]) link16

private theorem link14 : Tail (unit 168216 * (1:ℕ)) :=
  bridge f13 f10 1 2 17.8632 (by norm_num [unit, Fits, Below]) link15

private theorem link13 : Tail (unit 73633 * 2) :=
  bridge f8 f13 2 1 15.4955 (by norm_num [unit, Fits, Below]) link14

private theorem link12 : Tail (unit 130841 * (1:ℕ)) :=
  bridge f12 f8 1 2 14.0777 (by norm_num [unit, Fits, Below]) link13

private theorem link11 : Tail (unit 112092 * (1:ℕ)) :=
  bridge f11 f12 1 1 12.092 (by norm_num [unit, Fits, Below]) link12

private theorem link10 : Tail (unit 93007 * (1:ℕ)) :=
  bridge f10 f11 1 1 10.1987 (by norm_num [unit, Fits, Below]) link11

private theorem link9 : Tail (unit 42328 * 2) :=
  bridge f9 f10 2 1 8.6041 (by norm_num [unit, Fits, Below]) link10

private theorem link8 : Tail (unit 73633 * (1:ℕ)) :=
  bridge f8 f9 1 2 8.135 (by norm_num [unit, Fits, Below]) link9

private theorem link7 : Tail (unit 63804 * (1:ℕ)) :=
  bridge f7 f8 1 1 6.842 (by norm_num [unit, Fits, Below]) link8

private theorem link6 : Tail (unit 50435 * (1:ℕ)) :=
  bridge f6 f7 1 1 5.6747 (by norm_num [unit, Fits, Below]) link7

private theorem link5 : Tail (unit 40929 * (1:ℕ)) :=
  bridge f5 f6 1 1 4.4561 (by norm_num [unit, Fits, Below]) link6

private theorem link4 : Tail (unit 32830 * (1:ℕ)) :=
  bridge f4 f5 1 1 3.6691 (by norm_num [unit, Fits, Below]) link5

private theorem link3 : Tail (unit 25863 * (1:ℕ)) :=
  bridge f3 f4 1 1 2.8326 (by norm_num [unit, Fits, Below]) link4

private theorem link2 : Tail (unit 21967 * (1:ℕ)) :=
  bridge f2 f3 1 1 2.4768 (by norm_num [unit, Fits, Below]) link3

theorem full_range : Tail (unit 16103 * (1:ℕ)) :=
  bridge f1 f2 1 1 1.9322 (by norm_num [unit, Fits, Below]) link2

end TruthMines.Results.SidonNoise
