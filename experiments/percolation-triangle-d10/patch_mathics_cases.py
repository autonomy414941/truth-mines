"""The edge case of patch_mathics.py that Mathics code cannot set up: List made Orderless through Python.

    python3 patch_mathics_cases.py   (with the Mathics3 under test on the path)

f[{2, 1}] is defined after f[{1, 2}], so the ordered scan tries it first; with List Orderless it matches
f[{1, 2}] and the call returns reverse.  Patched and unpatched interpreters must print the same.
"""
from mathics.core.attributes import A_ORDERLESS
from mathics.core.load_builtin import import_and_load_builtins
from mathics.session import MathicsSession

import_and_load_builtins()
session = MathicsSession()
session.evaluate("Do[f[k] = k, {k, 1, 20}]; f[{1, 2}] = forward; f[{2, 1}] = reverse; SetAttributes[f, HoldAllComplete]")
definitions = session.evaluation.definitions
definitions.set_attributes("System`List", definitions.get_attributes("System`List") | A_ORDERLESS)
print("16 List made Orderless from Python:", session.evaluate("f[{1, 2}]"))
