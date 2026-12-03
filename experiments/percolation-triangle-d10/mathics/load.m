(* Load the SRW and general notebooks for dimension DIM.  Optional settings: STEPS replaces the notebook's
   explicit walk length 10; DATA names the directory in build/ that holds the data notebooks (default "data"),
   which the notebooks read from the working directory.  The notebooks' long loops exceed Mathics3's default
   $IterationLimit, so the limit is lifted. *)
$IterationLimit=10^15; $RecursionLimit=512;
SetDirectory[HERE<>"/build/"<>If[ValueQ[DATA],DATA,"data"]];
Get[HERE<>"/build/srw.m"];
Get[HERE<>"/build/general.m"];
