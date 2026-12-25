module

public import TruthMines.Results.SidonNoise.Upper

/-!
# Intermediate dilations of the certified noise profiles
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open Profiles

private theorem link38 : Tail (unit 149658 * 7) :=
  bridge f16 f17 7 6 107.6393 (by norm_num [unit, Fits, Below]) upper_range

private theorem link37 : Tail (unit 168216 * 6) :=
  bridge f13 f16 6 7 103.0831 (by norm_num [unit, Fits, Below]) link38

private theorem link36 : Tail (unit 241374 * 4) :=
  bridge f15 f13 4 6 99.1455 (by norm_num [unit, Fits, Below]) link37

private theorem link35 : Tail (unit 149658 * 6) :=
  bridge f16 f15 6 4 92.3979 (by norm_num [unit, Fits, Below]) link36

private theorem link34 : Tail (unit 168216 * 5) :=
  bridge f13 f16 5 6 87.1089 (by norm_num [unit, Fits, Below]) link35

private theorem link33 : Tail (unit 130841 * 6) :=
  bridge f12 f13 6 5 80.7352 (by norm_num [unit, Fits, Below]) link34

private theorem link32 : Tail (unit 186115 * 4) :=
  bridge f17 f12 4 6 77.042 (by norm_num [unit, Fits, Below]) link33

private theorem link31 : Tail (unit 241374 * 3) :=
  bridge f15 f17 3 4 73.5989 (by norm_num [unit, Fits, Below]) link32

private theorem link30 : Tail (unit 168216 * 4) :=
  bridge f13 f15 4 3 69.4654 (by norm_num [unit, Fits, Below]) link31

private theorem link29 : Tail (unit 204982 * 3) :=
  bridge f14 f13 3 4 64.4731 (by norm_num [unit, Fits, Below]) link30

private theorem link28 : Tail (unit 186115 * 3) :=
  bridge f17 f14 3 3 58.5075 (by norm_num [unit, Fits, Below]) link29

private theorem link27 : Tail (unit 130841 * 4) :=
  bridge f12 f17 4 3 53.6886 (by norm_num [unit, Fits, Below]) link28

private theorem link26 : Tail (unit 241374 * 2) :=
  bridge f15 f12 2 4 50.6983 (by norm_num [unit, Fits, Below]) link27

private theorem link25 : Tail (unit 112092 * 4) :=
  bridge f11 f15 4 2 45.8906 (by norm_num [unit, Fits, Below]) link26

private theorem link24 : Tail (unit 204982 * 2) :=
  bridge f14 f11 2 4 43.3836 (by norm_num [unit, Fits, Below]) link25

private theorem link23 : Tail (unit 186115 * 2) :=
  bridge f17 f14 2 2 39.0069 (by norm_num [unit, Fits, Below]) link24

private theorem link22 : Tail (unit 168216 * 2) :=
  bridge f13 f17 2 2 35.3321 (by norm_num [unit, Fits, Below]) link23

private theorem link21 : Tail (unit 149658 * 2) :=
  bridge f16 f13 2 2 31.682 (by norm_num [unit, Fits, Below]) link22

theorem middle_range : Tail (unit 93007 * 3) :=
  bridge f10 f16 3 2 28.5504 (by norm_num [unit, Fits, Below]) link21

end TruthMines.Results.SidonNoise
