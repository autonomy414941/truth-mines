"""Give Mathics3 a dictionary lookup for definitions whose left side is a literal, such as Ivalue[1, 0, {1}] = 0.5.

Mathics3 keeps the down values of a symbol in a list: it scans the list to evaluate a call, and scans it again to
find a definition that a new one replaces.  A symbol with N tabulated values then costs O(N) per call and O(N^2)
to load.  The NoBLE notebooks tabulate thousands of SRW integrals, so they would run for days.  This patch keeps a
hash index of the literal, unconditional rules of each list and uses it for both scans.

A rule is indexed only if its left side is f[a1, a2, ...] with a user symbol f and arguments built from integers,
strings, symbols and lists.  Such a pattern matches exactly the identical expression: these atoms match only
themselves (a real number would also match a nearby real), and no other nested head can carry an attribute that
changes matching (an Orderless one could).  A lookup returns the indexed rule only when Mathics' ordered scan
would return the same rule.  Mathics keeps the list sorted by pattern precedence, but an assignment to
DownValues can store any order, so the index is used only for a list that is sorted and has at most one
unconditional rule per indexed left side.  It is not used when some other rule (a pattern, or a conditional or
non-indexed definition) has a precedence key at or below the hit's and could therefore come first, nor when f or
List has the attribute Orderless, Flat or OneIdentity (List is Locked, but Python code can change its attributes).  In every other case the full scan and Mathics' own insertion
run, so results do not change.

Usage: python3 patch_mathics.py SITE_PACKAGES_DIR   (idempotent)
"""
import os
import sys
from pathlib import Path


def write_new_file(path, text):
    """Replace path by a new file, so that a copy hard-linked elsewhere (an installer's cache) stays unchanged."""
    tmp = path.with_name(path.name + ".patch-tmp")
    tmp.write_text(text)
    os.replace(tmp, path)


root = Path(sys.argv[1]) / "mathics" / "core"
MARK = "# literal-rule index (patch_mathics.py)"

defs = root / "definitions.py"
text = defs.read_text()
if MARK not in text:
    old = "def insert_rule(values: List[BaseRule], rule: BaseRule) -> None:\n"
    assert old in text
    helper = f'''{MARK}
_LITERAL_INDEX = {{}}


_PLAIN_ATOMS = frozenset(("System`Integer", "System`String", "System`Symbol"))


def _plain(expr) -> bool:
    """An integer, string or symbol, or a list of plain expressions."""
    if not hasattr(expr, "elements"):
        return expr.get_head_name() in _PLAIN_ATOMS
    return expr.get_head_name() == "System`List" and all(_plain(element) for element in expr.elements)


def _is_literal(rule) -> bool:
    """An unconditional rule for a user symbol whose left side has only plain arguments."""
    replace = getattr(rule, "replace", None)
    if replace is None or replace.has_form("System`Condition", 2) or getattr(rule, "system", False):
        return False
    lhs = rule.pattern.expr
    name = getattr(getattr(lhs, "head", None), "name", "")
    return (bool(name) and not name.startswith("System`") and hasattr(lhs, "elements")
            and all(_plain(element) for element in lhs.elements))


def _literal_table(values):
    """[values, hash index of the literal rules as (rule, precedence key) or None if the index must not be used,
    len(values), smallest precedence key of the other rules or None], rebuilt if values changed behind its
    back."""
    entry = _LITERAL_INDEX.get(id(values))
    if entry is None or entry[0] is not values or entry[2] != len(values):
        table = {{}}
        others = []
        keys = [rule.pattern_precedence for rule in values]
        usable = all(keys[k] <= keys[k + 1] for k in range(len(keys) - 1))
        for rule, key in zip(values, keys):
            if not usable:
                break
            if _is_literal(rule):
                bucket = table.setdefault(hash(rule.pattern.expr), [])
                if any(existing.pattern.sameQ(rule.pattern) for existing, _ in bucket):
                    usable = False
                bucket.append((rule, key))
            else:
                others.append(key)
        entry = [values, table if usable else None, len(values), min(others) if others else None]
        _LITERAL_INDEX[id(values)] = entry
    return entry


def literal_rule(values, expr):
    """The rule that the ordered scan of values would apply to expr, if that is a literal, unconditional rule
    whose left side is expr and no other rule can come before it; otherwise None."""
    entry = _literal_table(values)
    if entry[1] is None:
        return None
    for rule, key in entry[1].get(hash(expr), ()):
        if rule.pattern.expr.sameQ(expr):
            if entry[3] is not None and entry[3] <= key:
                return None
            return rule
    return None


def _insert_literal_rule(values, rule) -> bool:
    """Insert rule as Mathics' insert_rule would, using the index; False (and nothing done) if it is unusable."""
    entry = _literal_table(values)
    if entry[1] is None:
        return False
    bucket = entry[1].setdefault(hash(rule.pattern.expr), [])
    for k, (existing, _) in enumerate(bucket):
        if existing.pattern.sameQ(rule.pattern):
            del bucket[k]
            for index, item in enumerate(values):
                if item is existing:
                    del values[index]
                    break
            break
    bisect.insort_left(values, rule, key=lambda x: x.pattern_precedence)
    bucket.append((rule, rule.pattern_precedence))
    entry[2] = len(values)
    return True


'''
    text = text.replace(old, helper + old, 1)
    old = '''    if not is_conditional(rule):
        for index, existing in enumerate(values):'''
    assert old in text
    text = text.replace(old, '''    if len(values) > 16 and _is_literal(rule) and _insert_literal_rule(values, rule):
        return
''' + old, 1)
    write_new_file(defs, text)

expr = root / "expression.py"
text = expr.read_text()
if MARK not in text:
    old = """                for rule in evaluation.definitions.get_downvalues(lookup_name):
                    yield rule
"""
    assert old in text
    new = f"""                {MARK}
                downvalues = evaluation.definitions.get_downvalues(lookup_name)
                from mathics.core.attributes import A_FLAT, A_ONE_IDENTITY, A_ORDERLESS
                from mathics.core.definitions import literal_rule

                literal_attributes = evaluation.definitions.get_attributes(lookup_name)
                literal_attributes |= evaluation.definitions.get_attributes("System`List")
                if len(downvalues) > 16 and not literal_attributes & (A_FLAT | A_ORDERLESS | A_ONE_IDENTITY):
                    hit = literal_rule(downvalues, new)
                    if hit is not None:
                        yield hit
                for rule in downvalues:
                    yield rule
"""
    text = text.replace(old, new, 1)
    write_new_file(expr, text)
print("patched")
