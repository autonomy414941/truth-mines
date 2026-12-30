# Independent field check for the almost quasisimple rows of
# Guralnick--Tiep, Theorem 3.8, Table I. Use ordinary character tables.
if LoadPackage("ctbllib") <> true then Error("CTblLib required"); fi;
Print(GAPInfo.Version, " CTblLib ", PackageInfo("ctbllib")[1].Version, "\n");

CheckFields := function(label, degree, conductor)
    local t, chars, c, v, fields;
    t := CharacterTable(label);
    if t = fail then Error("missing ",label); fi;
    chars := Filtered(Irr(t), c -> c[1] = degree and
                      Length(ClassPositionsOfKernel(c)) = 1);
    if Length(chars) = 0 then Error("no character ",label); fi;
    fields := [];
    for c in chars do
        v := ValuesOfClassFunction(c);
        if not (Conductor(v) = conductor or
                (label = "U3(3)" and degree = 7 and Conductor(v) = 1))
        then Error("conductor ",label); fi;
        if conductor = 11 and DegreeOverPrimeField(Field(v)) <> 2 then
            Error("expected quadratic field ",label);
        fi;
        Add(fields, Conductor(v));
    od;
    Print(label," ",degree," ",fields,"\n");
end;

for entry in [
    ["2.U4(2)", 4, 3], ["2.A6", 4, 1], ["2.A7", 4, 7],
    ["2.A5", 4, 1], ["2.L2(7)", 4, 7],
    ["U4(2)", 5, 3], ["A5", 5, 1], ["A6", 5, 1], ["L2(11)", 5, 11],
    ["U4(2)", 6, 1], ["6_1.U4(3)", 6, 3], ["L2(7)", 6, 1],
    ["3.A6", 6, 3], ["3.A7", 6, 3], ["6.L3(4)", 6, 3],
    ["U3(3)", 6, 1], ["2.J2", 6, 5],
    ["S6(2)", 7, 1], ["U3(3)", 7, 4],
    ["2.O8+(2)", 8, 1], ["U5(2)", 10, 1]
] do
    CallFuncList(CheckFields, entry);
od;
Print("All character-field checks passed.\n");
QUIT;
