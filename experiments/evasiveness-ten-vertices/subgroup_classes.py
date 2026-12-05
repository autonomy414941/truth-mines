"""List the subgroups of S_n (up to conjugacy) to which the fixed-point theorems apply.

For every class representative G the output file has one JSON line with

    order   the order of G
    gens    generators of G, each as the list of the images of 0, ..., n-1
    t2      a prime p such that G / O_p(G) is cyclic (1 when G is cyclic), or 0
    w2      for t2 > 0: [generators of P = O_p(G), an element g with G = <P, g>]
    t3      the primes q such that H = O^q(G) has H / O_r(H) cyclic for some prime r
    w3      for every q of t3: [q, generators of H, r (1 when H is cyclic), generators of
            O_r(H), an element h with H = <O_r(H), h>]
    orbits  the orbits of G on the 2-subsets of {0, ..., n-1}

O^q(G) is the smallest normal subgroup with a quotient of q-power order.

Usage: subgroup_classes.py N OUTPUT
"""
import json
import sys

from sage.all__sagemath_gap import libgap

GAP_CODE = r"""
ImageLists := function(elements, n)
  return List(elements, g -> List([1..n], i -> i^g - 1));
end;;
CycWitness := function(H, n)
  local p, P, hom, c, g;
  if IsCyclic(H) then
    c := MinimalGeneratingSet(H);
    if Length(c) = 0 then g := (); else g := c[1]; fi;
    return [1, [], ImageLists([g], n)[1]];
  fi;
  for p in PrimeDivisors(Size(H)) do
    P := PCore(H, p);
    if Size(P) > 1 and IsCyclic(H / P) then
      hom := NaturalHomomorphismByNormalSubgroup(H, P);
      c := MinimalGeneratingSet(Image(hom));
      if Length(c) = 0 then g := (); else g := PreImagesRepresentative(hom, c[1]); fi;
      return [p, ImageLists(GeneratorsOfGroup(P), n), ImageLists([g], n)[1]];
    fi;
  od;
  return [0, [], []];
end;;
QResidual := function(G, q)
  local gens, r;
  gens := [];
  for r in PrimeDivisors(Size(G)) do
    if r <> q then Append(gens, GeneratorsOfGroup(SylowSubgroup(G, r))); fi;
  od;
  if Length(gens) = 0 then return TrivialSubgroup(G); fi;
  return NormalClosure(G, Subgroup(G, gens));
end;;
DescribeSubgroups := function(n, out)
  local S, pairs, c, G, w2, w3, q, H, w, orbs;
  S := SymmetricGroup(n);
  pairs := Combinations([1..n], 2);
  PrintTo(out, "");
  for c in ConjugacyClassesSubgroups(S) do
    G := Representative(c);
    w2 := CycWitness(G, n);
    w3 := [];
    for q in PrimeDivisors(Size(G)) do
      H := QResidual(G, q);
      w := CycWitness(H, n);
      if w[1] <> 0 then
        Add(w3, [q, ImageLists(GeneratorsOfGroup(H), n), w[1], w[2], w[3]]);
      fi;
    od;
    orbs := Orbits(G, pairs, OnSets);
    AppendTo(out, Size(G), ";", ImageLists(GeneratorsOfGroup(G), n), ";", w2, ";", w3, ";",
             orbs, "\n");
  od;
end;;
"""


def main():
    n, out = int(sys.argv[1]), sys.argv[2]
    for statement in GAP_CODE.split(";;"):
        if statement.strip():
            libgap.eval(statement.strip() + ";")
    raw = out + ".raw"
    libgap.eval("SizeScreen([100000, 24]);")
    libgap.eval(f'DescribeSubgroups({n}, "{raw}");')
    text = open(raw).read().replace("\\\n", "")
    with open(out, "w") as handle:
        for line in text.splitlines():
            if not line.strip():
                continue
            order, gens, w2, w3, orbits = (json.loads(part.replace(" ", ""))
                                           for part in line.split(";"))
            orbits = [[[a - 1, b - 1] for a, b in orbit] for orbit in orbits]
            handle.write(json.dumps({
                "order": order, "gens": gens, "t2": w2[0], "w2": w2[1:] if w2[0] else [],
                "t3": [w[0] for w in w3], "w3": w3, "orbits": orbits}) + "\n")


if __name__ == "__main__":
    main()
