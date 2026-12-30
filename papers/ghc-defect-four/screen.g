# Exact character-table reduction of the small groups in Section 4.
# GAP 4.14.0, CTblLib 1.3.9.
if LoadPackage("ctbllib") <> true then Error("CTblLib required"); fi;
Print("GAP ", GAPInfo.Version, ", CTblLib ",
      PackageInfo("ctbllib")[1].Version, "\n");
names := [
    "L2(7)", "L2(8)", "L2(9)", "L2(11)", "L2(13)", "L2(16)", "L2(17)",
    "L2(19)", "L2(23)", "L2(25)", "L2(27)", "L2(29)", "L2(31)", "L2(32)",
    "L3(3)", "L3(4)", "L3(5)", "L3(7)", "L4(3)", "L5(2)", "U3(3)",
    "U3(4)", "U3(5)", "U3(7)", "U3(8)", "U4(2)", "U4(3)", "U5(2)",
    "U6(2)", "S4(4)", "S4(5)", "S6(2)", "S6(3)", "S8(2)", "O7(3)",
    "O8+(2)", "O8-(2)", "O10+(2)", "O10-(2)", "Sz(8)", "Sz(32)", "G2(3)",
    "G2(4)", "G2(5)", "3D4(2)", "2F4(2)'", "F4(2)", "M11", "M12",
    "M22", "M23", "M24", "J1", "J2", "J3", "HS",
    "McL", "He", "Ru", "Suz", "O'N", "Co1", "Co2",
    "Co3", "Fi22", "HN", "Th", "A5", "A6", "A7",
    "L4(5)", "S10(2)"
];;

screen := function(s)
    local S, mult, N, T, rows, c, n, conductor, fieldPrimes, costs,
          J, value, a, ord, small, used;
    S := CharacterTable(s);
    if S = fail then Error("Missing simple table ", s); fi;
    if Maximum(FactorsInt(Size(S))) < 13 then return 0; fi;
    mult := ExtensionInfoCharacterTable(S)[1];
    N := Identifier(S);
    if mult <> "" then N := Concatenation(mult, ".", N); fi;
    T := CharacterTable(N);
    if T = fail then Error("Missing covering table ", N); fi;
    rows := [];
    used := 0;
    for c in Irr(T) do
        n := c[1];
        if n < 2 or n > 320 then continue; fi;
        conductor := Conductor(ValuesOfClassFunction(c));
        fieldPrimes := Filtered(Set(FactorsInt(Maximum(2, conductor))),
                                p -> p >= 13);
        if IsEmpty(fieldPrimes) then continue; fi;
        costs := [];
        for J in [1..Length(c)] do
            value := c[J] * ComplexConjugate(c[J]);
            if value = n^2 then continue; fi;
            a := n - Maximum(EigenvaluesChar(c, J));
            ord := OrdersClassRepresentatives(T)[J];
            Add(costs, [a,ord]);
            if s = "L2(13)" and n in [6,7] and ord mod 13 <> 0 then
                if not value in [0,1] then Error("Semisimple trace"); fi;
            fi;
        od;
        if Minimum(costs)[1] > 8 then continue; fi;
        used := used + 1;
        small := Set(Filtered(costs, t -> t[1] <= 4));
        Add(rows, [n, conductor, Minimum(costs)[1], small]);
    od;
    if used > 0 then Print(N, " ", used, " ", Set(rows), "\n"); fi;
    return 1;
end;;

Print("Simple groups before order filter ", Length(names), "\n");
Print("Covering tables read ", Sum(List(names, screen)), "\n");
for pair in [["L2(16).2", 15], ["L3(3).2", 16]] do
    groupTable := CharacterTable(pair[1]);;
    if groupTable = fail or ForAny(Irr(groupTable), c -> c[1] = pair[2])
    then Error("Extension check ", pair); fi;
    Print("No character of degree ", pair[2], " in ", pair[1], "\n");
od;
QUIT;
